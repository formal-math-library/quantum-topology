import Canon.Bridge.Proofs.FactorizationHomology.Endgame.Assembly

/-!
# The value of a path of one framed point

On the surface of a gluing pattern a framed point has a free module as its value, and a path of the
point acts on it by powers of the twist and by the jumps at the handles that it crosses.  The action
of a whole path is read off a continuous argument of its framing and a function that keeps account
of the jumps.

## Main results

* `FurtherNotions.ModuliAlgebra.onePointIso`: the value of one framed point.
* `FurtherNotions.ModuliAlgebra.patternValue_map_onePoint`: the value of a path.
-/

open CategoryTheory MonoidalCategory Set Topology Complex
open Canon Canon.GluingPattern Canon.ListedMove
open scoped unitInterval Real

noncomputable section

namespace FurtherNotions.ModuliAlgebra

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {a : Mon A}
  {n : ℕ} {P : Canon.GluingPattern n}

variable (a) in
/-- The value of a list of one index is the free module on its label. -/
def singleValueIso : value a [(0 : Fin 1)] ≅ Pi.eval (fun _ : Fin 1 => A) 0 ⋙ freeModule a :=
  Functor.isoWhiskerRight (NatIso.ofComponents (fun X => ρ_ (X 0)) fun η => by
    show (η 0 ⊗ₘ 𝟙 (𝟙_ A)) ≫ (ρ_ _).hom = (ρ_ _).hom ≫ η 0
    rw [tensorHom_id, rightUnitor_naturality]) (freeModule a)

/-- The value at one framed point is the free module on its label. -/
def onePointIso (c : P.PointFamily 1) :
    keyValue a (P.key c) ≅ Pi.eval (fun _ : Fin 1 => A) 0 ⋙ freeModule a :=
  eqToIso (congrArg (value a) (keyList_fin_one _)) ≪≫ singleValueIso a

/-- An automorphism of the free modules, on the label of the only point. -/
abbrev onLabel (Φ : freeModule a ≅ freeModule a) :
    Pi.eval (fun _ : Fin 1 => A) 0 ⋙ freeModule a ≅ Pi.eval (fun _ : Fin 1 => A) 0 ⋙ freeModule a :=
  Functor.isoWhiskerLeft _ Φ

/-- A jump of a single index is the given automorphism on its label. -/
theorem jumpHead_singleValueIso (Φ : freeModule a ≅ freeModule a) :
    jumpHead Φ (0 : Fin 1) [] ≪≫ singleValueIso a = singleValueIso a ≪≫ onLabel Φ := by
  ext X : 3
  have h := freeModuleTensorMap_unit a (Φ.hom.app (X 0))
  exact h

variable [BraidedCategory A] [BalancedBraided A] (J : Fin n → (freeModule a ≅ freeModule a))

variable (a) in
/-- A power of the twist on the free modules. -/
def freeTwist (m : ℤ) : freeModule a ≅ freeModule a :=
  NatIso.ofComponents (fun x => (freeModule a).mapIso (twistPower m x)) fun f => by
    show (freeModule a).map f ≫ (freeModule a).map _ = (freeModule a).map _ ≫ (freeModule a).map f
    rw [← Functor.map_comp, ← Functor.map_comp, twistPower_naturality]

/-- The turns of a single framed point are a power of the twist on its label. -/
theorem turnValue_onePointIso (m : Fin 1 → ℤ) (c : P.PointFamily 1) :
    turnValue a m (keyList (P.key c)) ≪≫ onePointIso c =
      onePointIso c ≪≫ onLabel (freeTwist a (m 0)) := by
  have h : turnValue a m [(0 : Fin 1)] ≪≫ singleValueIso a =
      singleValueIso a ≪≫ onLabel (freeTwist a (m 0)) := by
    ext X : 3
    show (freeModule a).map ((twistPower (m 0) (X 0)).hom ⊗ₘ 𝟙 (𝟙_ A)) ≫
      (freeModule a).map (ρ_ (X 0)).hom =
        (freeModule a).map (ρ_ (X 0)).hom ≫ (freeModule a).map (twistPower (m 0) (X 0)).hom
    rw [← Functor.map_comp, ← Functor.map_comp, tensorHom_id, rightUnitor_naturality]
  rw [onePointIso, ← Iso.trans_assoc, turnValue_comm, Iso.trans_assoc, h, Iso.trans_assoc]

/-- What a small move of one point does to the free modules. -/
def jumpOf : Option (Fin n) → (freeModule a ≅ freeModule a)
  | none => Iso.refl _
  | some b => J b

/-- The value of a small move of one point. -/
theorem moveValue_onePoint (c y : P.PointFamily 1) :
    moveValue J c y ≪≫ onePointIso y =
      onePointIso c ≪≫ onLabel (freeTwist a (turns c y 0) ≪≫ jumpOf J (P.jumps c y 0)) := by
  rw [onLabel, Functor.isoWhiskerLeft_trans, ← Iso.trans_assoc, ← turnValue_onePointIso]
  rcases h : P.jumps c y 0 with - | b
  · rw [moveValue_of_jumps_eq_none J fun i => by rw [Fin.fin_one_eq_zero i, h],
      braid_eq_eqToIso ((keyList_fin_one _).trans (keyList_fin_one _).symm), Iso.trans_assoc,
      Iso.trans_assoc]
    congr 1
    ext X : 3
    simp [onePointIso, jumpOf]
  · have hlist : jumpList (P.jumps c y) = [(0, b)] :=
      List.perm_singleton.1 ((List.perm_ext_iff_of_nodup
        ((nodup_map_fst_jumpList _).of_map _) (List.nodup_singleton _)).2 fun x => by
          obtain ⟨i, p⟩ := x
          obtain rfl := Fin.fin_one_eq_zero i
          simp [mem_jumpList, h, eq_comm])
    let k₁ := keysOf (P.landKey c) (Function.update (fun _ => none) 0 (some b))
    have hs := step_eq_jumpHead (J b) (j := (0 : Fin 1)) (L := []) (k := P.key c) (k' := k₁)
      (keyList_fin_one _) (keyList_fin_one _) (congrArg (value a) (keyList_fin_one _))
      (congrArg (value a) (keyList_fin_one _).symm)
    have hb := braid_eq_eqToIso (a := a) (k := k₁) (k' := P.key y)
      ((keyList_fin_one _).trans (keyList_fin_one _).symm)
    have key : (step (J b) (P.key c) k₁ 0 ≪≫ braid a k₁ (P.key y)) ≪≫ onePointIso y =
        onePointIso c ≪≫ onLabel (J b) := by
      rw [hb, onePointIso, onePointIso, Iso.trans_assoc (eqToIso _) (singleValueIso a),
        ← jumpHead_singleValueIso]
      ext1
      simp only [Iso.trans_hom, hs, eqToIso.hom]
      simp
    rw [moveValue, hlist]
    exact (Iso.trans_assoc _ _ _).trans
      ((congrArg (turnValue a (turns c y) _ ≪≫ ·) key).trans (Iso.trans_assoc _ _ _).symm)

omit [BraidedCategory A] [BalancedBraided A] in
/-- On the label, a composite of automorphisms is the composite of their actions. -/
theorem onLabel_trans (Φ Ψ : freeModule a ≅ freeModule a) :
    onLabel (Φ ≪≫ Ψ) = onLabel Φ ≪≫ onLabel Ψ :=
  Functor.isoWhiskerLeft_trans _ _ _

variable (a) in
/-- The power of the twist with exponent zero is the identity. -/
theorem freeTwist_zero : freeTwist a 0 = Iso.refl _ := by
  ext x : 3
  show (freeModule a).map (twistPower 0 x).hom = 𝟙 _
  rw [twistPower_zero]
  exact (freeModule a).map_id x

/-- The power of the twist with a sum as its exponent is a composite of two powers. -/
theorem freeTwist_add (m m' : ℤ) : freeTwist a (m + m') = freeTwist a m ≪≫ freeTwist a m' := by
  ext x : 3
  show (freeModule a).map (twistPower (m + m') x).hom =
    (freeModule a).map (twistPower m x).hom ≫ (freeModule a).map (twistPower m' x).hom
  rw [twistPower_add, Iso.trans_hom, Functor.map_comp]

/-- The powers of the twist commute with the automorphisms of the free modules. -/
theorem freeTwist_comm (m : ℤ) (Φ : freeModule a ≅ freeModule a) :
    freeTwist a m ≪≫ Φ = Φ ≪≫ freeTwist a m := by
  ext x : 3
  exact Φ.hom.naturality _

variable {J} (hJ : P.JumpsExchange J)

/-- **The value of a path of one framed point**, read off a continuous argument of its framing and
a function `Φ` that keeps account of its jumps. -/
theorem patternValue_map_onePoint {c c' : P.PointFamily 1} (p : Path c c') {θ : I → ℝ}
    (hθ : Continuous θ)
    (hf : ∀ t, ∃ u : ℝ, 0 < u ∧ (p t).framing 0 = u * exp ((θ t : ℂ) * Complex.I))
    (Φ : I → (freeModule a ≅ freeModule a))
    (hΦ : ∀ s, ∀ᶠ t in 𝓝 s, p t ∈ P.moveNhd (p s) →
      Φ t = Φ s ≪≫ jumpOf J (P.jumps (p s) (p t) 0)) :
    (patternValue J hJ 1).map (pathHom p) ≫ (onePointIso c').hom =
      (onePointIso c).hom ≫ (onLabel (freeTwist a (toIocDiv Real.two_pi_pos (-π) (θ 1) -
        toIocDiv Real.two_pi_pos (-π) (θ 0)) ≪≫ (Φ 0).symm ≪≫ Φ 1)).hom := by
  let k : I → ℤ := fun t => toIocDiv Real.two_pi_pos (-π) (θ t)
  let V : I → (freeModule a ≅ freeModule a) := fun t => freeTwist a (k t) ≪≫ Φ t
  let U : I → Set I := fun s => {t | p t ∈ interior (P.moveNhd (p s)) ∧ |θ t - θ s| < π ∧
    (p t ∈ P.moveNhd (p s) → Φ t = Φ s ≪≫ jumpOf J (P.jumps (p s) (p t) 0))}
  have hU : ∀ s, U s ∈ 𝓝 s := fun s =>
    (p.continuous.continuousAt.eventually_mem
      (interior_mem_nhds.2 (P.moveNhd_mem_nhds _))).and
      ((hθ.continuousAt.eventually_mem (Metric.ball_mem_nhds _ Real.pi_pos)).and (hΦ s))
  have step : ∀ s, ∀ t ∈ U s, moveValue J (p s) (p t) ≪≫ onePointIso (p t) ≪≫ (onLabel (V t)).symm =
      onePointIso (p s) ≪≫ (onLabel (V s)).symm := by
    rintro s t ⟨hm, hd, hj⟩
    have hm' := interior_subset hm
    have ht : turns (p s) (p t) 0 = k t - k s := by
      obtain ⟨u, hu, e⟩ := hf s
      obtain ⟨u', hu', e'⟩ := hf t
      rw [turns, e, e', turnCount_polar hu hu' hd]
    have hV : V t = V s ≪≫ freeTwist a (k t - k s) ≪≫ jumpOf J (P.jumps (p s) (p t) 0) := by
      have e : freeTwist a (k t) = freeTwist a (k s) ≪≫ freeTwist a (k t - k s) := by
        rw [← freeTwist_add, add_sub_cancel]
      simp only [V]
      rw [hj hm', e, Iso.trans_assoc, Iso.trans_assoc, ← Iso.trans_assoc (freeTwist a (k t - k s)),
        freeTwist_comm _ (Φ s), Iso.trans_assoc]
    rw [← Iso.trans_assoc, moveValue_onePoint, ht, hV, Iso.trans_assoc, onLabel_trans (V s)]
    congr 1
    ext1
    simp
  let F := FundamentalGroupoid.map p.toContinuousMap ⋙ patternValue J hJ 1
  let N : F ⟶ (Functor.const _).obj (Pi.eval (fun _ : Fin 1 => A) 0 ⋙ freeModule a) :=
    natTransOfShortPaths U hU (fun s => (onePointIso (p s) ≪≫ (onLabel (V s)).symm).hom)
      fun s t γ hγ => by
        have hr : range (γ.map p.continuous) ⊆ interior (P.moveNhd (p s)) := by
          rintro _ ⟨x, rfl⟩
          exact (hγ ⟨x, rfl⟩).1
        refine (congrArg (· ≫ _) (patternValue_map_short J hJ _ hr)).trans
          (Eq.trans ?_ (Category.comp_id _).symm)
        exact congrArg Iso.hom (step s t (hγ ⟨1, γ.target⟩))
  let idPath : Path (0 : I) 1 := ⟨⟨id, continuous_id⟩, rfl, rfl⟩
  have hN : (patternValue J hJ 1).map (pathHom (idPath.map p.continuous)) ≫
      (onePointIso (p 1) ≪≫ (onLabel (V 1)).symm).hom =
        (onePointIso (p 0) ≪≫ (onLabel (V 0)).symm).hom :=
    (N.naturality (X := ⟨0⟩) (Y := ⟨1⟩) (Path.Homotopic.Quotient.mk idPath)).trans
      (Category.comp_id _)
  have cast : ∀ {x y : P.PointFamily 1} (q : Path x y) (q' : Path c c'),
      x = c → y = c' → (∀ t, q t = q' t) →
        (patternValue J hJ 1).map (pathHom q) ≫ (onePointIso y ≪≫ (onLabel (V 1)).symm).hom =
          (onePointIso x ≪≫ (onLabel (V 0)).symm).hom →
        (patternValue J hJ 1).map (pathHom q') ≫ (onePointIso c').hom =
          (onePointIso c).hom ≫ (onLabel ((V 0).symm ≪≫ V 1)).hom := by
    rintro x y q q' rfl rfl e h
    obtain rfl : q = q' := Path.ext (funext e)
    have key : ∀ {X Y Z : (Fin 1 → A) ⥤ (actionMonad a A).Algebra} (m : X ⟶ Y) (e : Y ≅ Z)
        (e' : X ≅ Z) (v w : Z ≅ Z), m ≫ (e ≪≫ v.symm).hom = (e' ≪≫ w.symm).hom →
          m ≫ e.hom = e'.hom ≫ (w.symm ≪≫ v).hom := fun m e e' v w h => by
      have h' := congrArg (· ≫ v.hom) h
      simpa using h'
    exact (key _ _ _ _ _ h).trans
      (congrArg (fun i => _ ≫ Iso.hom i) (onLabel_trans (V 0).symm (V 1)).symm)
  refine (cast (idPath.map p.continuous) p p.source p.target (fun _ => rfl) hN).trans ?_
  have e : freeTwist a (k 1) = freeTwist a (k 0) ≪≫ freeTwist a (k 1 - k 0) := by
    rw [← freeTwist_add, add_sub_cancel]
  have hV : (V 0).symm ≪≫ V 1 = freeTwist a (k 1 - k 0) ≪≫ (Φ 0).symm ≪≫ Φ 1 := by
    simp only [V]
    rw [e, Iso.trans_symm, Iso.trans_assoc, Iso.trans_assoc,
      ← Iso.trans_assoc (freeTwist a (k 0)).symm, Iso.symm_self_id, Iso.refl_trans,
      ← Iso.trans_assoc, ← freeTwist_comm, Iso.trans_assoc]
  rw [hV]

end FurtherNotions.ModuliAlgebra

end
