/-
Sections of the sheaves of odd cochains of a double cover with a section.
-/
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.FurtherTheory.LagrangianFloer.OddSimplices
import Canon.Lemmas.FurtherTheory.LagrangianFloer.SheafifyQuasiIso

/-!
# Sections of the sheaves of odd cochains

Over a paracompact open set over which the double cover has a section, the complex of odd cochains
is quasi-isomorphic to the complex of the sections of its sheafification.

## Main results

* `FurtherTheory.LagrangianFloer.quasiIso_oddUnit`.
-/

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicTopology Simplicial Topology

noncomputable section

namespace FurtherTheory.LagrangianFloer

open FarTopology FarTopology.SkeinFloer

variable {k : Type} [Field k]

/-- A map of complexes of modules which is surjective with acyclic kernel is a
quasi-isomorphism. -/
theorem quasiIso_of_surjective {K D : CochainComplex (ModuleCat.{0} k) ℤ} (f : K ⟶ D)
    (hs : ∀ i, Function.Surjective (f.f i))
    (hk : ∀ i j, i + 1 = j → ∀ z : K.X j, K.d j (j + 1) z = 0 → f.f j z = 0 →
      ∃ u : K.X i, f.f i u = 0 ∧ K.d i j u = z) : QuasiIso f := by
  have hf : ∀ i j (a : K.X i), D.d i j (f.f i a) = f.f j (K.d i j a) := fun i j a =>
    ConcreteCategory.congr_hom (f.comm i j) a
  have hd : ∀ i j l (a : K.X i), K.d j l (K.d i j a) = 0 := fun i j l a =>
    ConcreteCategory.congr_hom (K.d_comp_d i j l) a
  refine ⟨fun i => ?_⟩
  rw [quasiIsoAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp),
    ShortComplex.quasiIso_iff_forall_cycle]
  constructor
  · intro w hw
    obtain ⟨z, rfl⟩ := hs i w
    obtain ⟨u, hu, hz⟩ := hk i (i + 1) rfl (K.d i (i + 1) z) (hd _ _ _ _) ((hf _ _ _).symm.trans hw)
    refine ⟨z - u, 0, (map_sub _ _ _).trans (sub_eq_zero.2 hz.symm), (map_zero _).trans ?_⟩
    refine (sub_eq_zero.2 ((map_sub (f.f i).hom z u).trans ?_)).symm
    exact (congrArg (f.f i z - ·) hu).trans (sub_zero _)
  · intro (z : K.X i) (y : D.X (i - 1)) hz hy
    obtain ⟨y, rfl⟩ := hs _ y
    obtain ⟨u, hu, hu'⟩ := hk (i - 1) i (by simp) (z - K.d (i - 1) i y)
      ((map_sub _ _ _).trans (sub_eq_zero.2 (hz.trans (hd _ _ _ _).symm)))
      ((map_sub _ _ _).trans (sub_eq_zero.2 (hy.symm.trans (hf _ _ _))))
    exact ⟨y + u, (map_add _ _ _).trans ((congrArg (K.d (i - 1) i y + ·) hu').trans
      (add_sub_cancel _ _))⟩

variable {Y : TopCat.{0}} {r : Over Y} {σ : r ⟶ r}

/-- The values of an odd cochain on two simplices with the same projection vanish together. -/
theorem cochainOf_eq_zero_iff (h : IsCover r σ) {n : ℕ} (V : Opens Y)
    (a : ((oddCochainPresheaf k r σ).X (n : ℤ)).obj (op V))
    {e e' : (TopCat.toSSet.obj (TopCat.of (spaceOver r V))) _⦋n⦌}
    (he : singularSimplexMap n (projOver r V) e = singularSimplexMap n (projOver r V) e') :
    cochainOf V a e = 0 ↔ cochainOf V a e' = 0 := by
  have hodd := congrFun (mem_range_cochainOf_iff.1 ⟨a, rfl⟩) e'
  rcases h.eq_or_eq_of_comp_eq ⟨fun t => (SingularSimplex.toMap e t).1, by fun_prop⟩
    ⟨fun t => (SingularSimplex.toMap e' t).1, by fun_prop⟩ (fun t => congrArg Subtype.val
      (DFunLike.congr_fun (congrArg SingularSimplex.toMap he) t)) with h' | h'
  · rw [simplex_ext fun t => Subtype.ext (h' t)]
  · rw [show e = singularSimplexMap n (mapOver σ V).hom e' from
      simplex_ext fun t => Subtype.ext (h' t)]
    exact (Eq.congr_left hodd).trans neg_eq_zero

/-- A section of the cover over `V` is a choice of a sheet. -/
theorem isSheet_of_section [T2Space Y] (h : IsCover r σ) {V : Opens Y}
    (s : TopCat.of V ⟶ spaceOver r V) (hs : ∀ v, r.hom (s v).1 = v.1) :
    IsSheet (TopCat.ofHom (projOver r V)) (mapOver σ V) s where
  t2 := by
    have := h.isDoubleCovering.1.t2Space
    exact inferInstanceAs (T2Space {e : r.left // r.hom e ∈ V})
  section_proj := TopCat.ext fun v => Subtype.ext (hs v)
  deck_proj := TopCat.ext fun e => Subtype.ext (IsCover.hom_apply e.1)
  deck_deck := TopCat.ext fun e => Subtype.ext (h.apply_apply e.1)
  cover e := by
    by_cases he : e = s (projOver r V e)
    · exact .inl he
    · exact .inr (Subtype.ext (h.apply_eq_of_ne (fun h' => he (Subtype.ext h'))
        (hs (projOver r V e)).symm).symm)
  free v hv := h.apply_ne _ (congrArg Subtype.val hv)


section Unit

variable (k r σ) in
/-- The sections of the sheaves of odd cochains given by odd cochains. -/
abbrev oddUnit : oddCochainPresheaf k r σ ⟶
    ((TopCat.Sheaf.forget (ModuleCat.{0} k) Y).mapHomologicalComplex _).obj
      (((sheafify k Y).mapHomologicalComplex _).obj (oddCochainPresheaf k r σ)) :=
  (sheafifyAdjunction k Y).mapComplexes.unit.app (oddCochainPresheaf k r σ)

section Lifts

variable {n : ℕ}
  {L : C(stdSimplex ℝ (Fin (n + 1)), Y) → C(stdSimplex ℝ (Fin (n + 1)), r.left)}
  (hL : ∀ f t, r.hom (L f t) = f t) (h : IsCover r σ) (V : Opens Y)

/-- The section of an odd cochain corresponds to that of the cochain of its values on lifts. -/
theorem sheafify_restrictToLifts_oddUnit (a : ((oddCochainPresheaf k r σ).X (n : ℤ)).obj (op V)) :
    ((sheafify k Y).map (restrictToLifts k σ hL)).hom.app (op V)
        (((oddUnit k r σ).f (n : ℤ)).app (op V) a) =
      CochainSheaf.toSection k V ((restrictToLifts k σ hL).app (op V) a) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((sheafifyAdjunction k Y).unit.naturality (restrictToLifts k σ hL)) (op V)) a).symm

include h

/-- The sections of the sheaf of odd cochains correspond to those of the sheaf of cochains. -/
theorem bijective_sheafify_restrictToLifts : Function.Bijective
    (((sheafify k Y).map (restrictToLifts k σ hL)).hom.app (op V)) := by
  have := isIso_restrictToLifts (k := k) hL h
  have : IsIso ((TopCat.Sheaf.forget (ModuleCat.{0} k) Y).map
    ((sheafify k Y).map (restrictToLifts k σ hL))) := inferInstance
  exact (ConcreteCategory.isIso_iff_bijective _).1 (NatIso.isIso_app_of_isIso
    ((TopCat.Sheaf.forget (ModuleCat.{0} k) Y).map ((sheafify k Y).map (restrictToLifts k σ hL))) _)

/-- The section given by an odd cochain is zero exactly when its values on lifts give the zero
section. -/
theorem oddUnit_eq_zero_iff (a : ((oddCochainPresheaf k r σ).X (n : ℤ)).obj (op V)) :
    ((oddUnit k r σ).f (n : ℤ)).app (op V) a = 0 ↔
      CochainSheaf.toSection k V ((restrictToLifts k σ hL).app (op V) a) = 0 := by
  rw [← sheafify_restrictToLifts_oddUnit]
  exact (map_eq_zero_iff _ (bijective_sheafify_restrictToLifts hL h V).1).symm

end Lifts

variable (h : IsCover r σ)
include h

/-- Every section over a paracompact open set is given by an odd cochain. -/
theorem oddUnit_surjective [T2Space Y] (V : Opens Y) [ParacompactSpace V] (i : ℤ) :
    Function.Surjective (((oddUnit k r σ).f i).app (op V)) := by
  rcases lt_or_ge i 0 with hi | hi
  · intro s
    exact ⟨0, (map_zero _).trans (TopCat.SheafComplex.eq_zero_of_isZero
      (F := ((sheafify k Y).mapHomologicalComplex _).obj (oddCochainPresheaf k r σ))
      ((sheafify k Y).map_isZero (isZero_oddCochainPresheaf_X k r σ hi)) s).symm⟩
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    choose L hL using h.exists_lift (n := n)
    intro s
    obtain ⟨φ, hφ⟩ := CochainSheaf.toSection_surjective (k := k) (n := n) (U := V)
      (((sheafify k Y).map (restrictToLifts k σ hL)).hom.app (op V) s)
    obtain ⟨a, rfl⟩ := (bijective_restrictToLifts hL h V).2 φ
    exact ⟨a, (bijective_sheafify_restrictToLifts hL h V).1
      ((sheafify_restrictToLifts_oddUnit hL V a).trans hφ)⟩

/-- **Over a paracompact open set over which the cover has a section** the odd cochains are
quasi-isomorphic to the sections of their sheaves. -/
theorem quasiIso_oddUnit [T2Space Y] (V : Opens Y) [ParacompactSpace V]
    (s : TopCat.of V ⟶ spaceOver r V) (hs : ∀ v, r.hom (s v).1 = v.1) :
    QuasiIso (((valueAt k V).mapHomologicalComplex _).map (oddUnit k r σ)) := by
  let K := ((valueAt k V).mapHomologicalComplex (ComplexShape.up ℤ)).obj (oddCochainPresheaf k r σ)
  let ι : K ⟶ (cochainFunctor k).obj (op (spaceOver r V)) :=
    ((valueAt k V).mapHomologicalComplex _).map (oddCochainPresheafι k r σ)
  have hι : IsOddPartInclusion (mapOver σ V) ι := fun i => oddCochainPresheafι_app i V
  have hiso := isIso_sheetHom (isSheet_of_section h s hs) hι
  let f := sheetHom ι s
  have hf : ∀ i, Function.Bijective (f.f i) := fun i =>
    (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  -- the cochain on `V` of an odd cochain
  let c : ∀ n : ℕ, K.X (n : ℤ) → singularCochain V k n := fun n z =>
    cochainFunctorXEquiv k V n (f.f (n : ℤ) z)
  have hc : ∀ n, Function.Bijective (c n) := fun n =>
    (cochainFunctorXEquiv k V n).bijective.comp (hf n)
  have hcd : ∀ n z, c (n + 1) (K.d (n : ℤ) ((n + 1 : ℕ) : ℤ) z) =
      singularCoboundary k V k n (c n z) := fun n z =>
    (congrArg _ (ConcreteCategory.congr_hom
      (f.comm (n : ℤ) ((n + 1 : ℕ) : ℤ)) z).symm).trans (cochainFunctorXEquiv_d k n _)
  -- it gives the zero section exactly when the odd cochain does
  have hcz : ∀ (n : ℕ) z, ((oddUnit k r σ).f (n : ℤ)).app (op V) z = 0 ↔
      CochainSheaf.toSection k V (c n z) = 0 := fun n z => by
    choose L hL using h.exists_lift (n := n)
    have hv : ∀ ρ, (restrictToLifts k σ hL).app (op V) z ρ = 0 ↔ c n z ρ = 0 := fun ρ => by
      refine (cochainOf_eq_zero_iff h V z (e' := singularSimplexMap n s.hom ρ) ?_).trans ?_
      · exact (map_projOver_liftOver hL V ρ).trans (simplex_ext fun t => Subtype.ext (hs _).symm)
      · exact (Eq.congr_left (congrFun (cochainFunctorXEquiv_map k s.hom n (ι.f (n : ℤ) z)) ρ)).symm
    refine (oddUnit_eq_zero_iff hL h V z).trans ((CochainSheaf.toSection_eq_zero_iff _).trans
      (Iff.trans ?_ (CochainSheaf.toSection_eq_zero_iff _).symm))
    exact exists_congr fun 𝒰 => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun ρ => imp_congr_right fun _ => hv ρ
  refine quasiIso_of_surjective _ (oddUnit_surjective h V) fun i j hij (z : K.X j) hz hz0 => ?_
  suffices (j ≤ 0 → z = 0) ∧ (0 < j → ∃ u : K.X i, ((oddUnit k r σ).f i).app (op V) u = 0 ∧
      K.d i j u = z) by
    rcases le_or_gt j 0 with hj | hj
    · exact ⟨0, map_zero _, (map_zero _).trans (this.1 hj).symm⟩
    · exact this.2 hj
  rcases lt_or_ge j 0 with hj | hj
  · have := ModuleCat.subsingleton_of_isZero
      ((valueAt k V).map_isZero (isZero_oddCochainPresheaf_X k r σ hj))
    exact ⟨fun _ => this.elim _ _, fun h => absurd h (by omega)⟩
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  obtain ⟨𝒰, ho, hcov, hv⟩ := (CochainSheaf.toSection_eq_zero_iff _).1 ((hcz n z).1 hz0)
  obtain ⟨-, h0, hm⟩ := exists_small_cochain_operators (R := k) (A := k) (𝒰 := 𝒰) (by
    rw [← hcov, Set.sUnion_eq_biUnion]
    exact Set.iUnion₂_congr fun V hV => (ho V hV).interior_eq)
  have hc0 : ∀ n, c n 0 = 0 := fun n => (congrArg _ (map_zero _)).trans (map_zero _)
  have hdz : singularCoboundary k V k n (c n z) = 0 :=
    (hcd n z).symm.trans ((congrArg (c (n + 1)) hz).trans (hc0 _))
  cases n with
  | zero =>
    exact ⟨fun _ => (hc 0).1 ((h0 _ hv hdz).trans (hc0 0).symm), fun h => absurd h (by simp)⟩
  | succ m =>
    refine ⟨fun h => absurd h (by simp), fun _ => ?_⟩
    obtain rfl : i = (m : ℤ) := by
      push_cast at hij
      omega
    obtain ⟨ζ, hζ, hdζ⟩ := hm m _ hv hdz
    obtain ⟨u, rfl⟩ := (hc m).2 ζ
    exact ⟨u, (hcz m u).2 ((CochainSheaf.toSection_eq_zero_iff _).2 ⟨𝒰, ho, hcov, hζ⟩),
      (hc (m + 1)).1 ((hcd m u).trans hdζ)⟩

end Unit

/-- An inverse image of a double cover has a section near the inverse image of every point. -/
theorem exists_sheet {X : TopCat.{0}} (G : Y ⟶ X) {q : Over X} {τ : q ⟶ q}
    (hq : IsCover q τ) (hr : IsCover r σ) (m : (Over.map G).obj r ⟶ q)
    (w : (Over.map G).map σ ≫ m = m ≫ τ) (x : X) (V : Opens X) (hx : x ∈ V) :
    ∃ W : Opens X, W ≤ V ∧ x ∈ W ∧
      ∃ s : TopCat.of ((Opens.map G).obj W) ⟶ spaceOver r ((Opens.map G).obj W),
        ∀ v, r.hom (s v).1 = v.1 := by
  have hm : ∀ e, q.hom (m.left e) = G (r.hom e) := fun e => ConcreteCategory.congr_hom (Over.w m) e
  have hmσ : ∀ e, m.left (σ.left e) = τ.left (m.left e) := fun e =>
    ConcreteCategory.congr_hom (congrArg (fun f => f.left) w) e
  obtain ⟨e₀, rfl⟩ := Set.nonempty_of_ncard_ne_zero
    ((hq.isDoubleCovering.2 x).trans_ne two_ne_zero)
  obtain ⟨φ, he₀, hφ⟩ := hq.isDoubleCovering.1.isLocalHomeomorph e₀
  have hφ' : ∀ x ∈ φ.target, q.hom (φ.symm x) = x := fun x hx =>
    (congrFun hφ _).trans (φ.right_inv hx)
  let W : Opens X := ⟨φ.target, φ.open_target⟩ ⊓ V
  -- the point of `r` over `y` which goes to the chosen point of `q`
  have hex : ∀ y : (Opens.map G).obj W,
      ∃ e, r.hom e = y.1 ∧ m.left e = φ.symm (G y.1) := fun y => by
    obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero
      ((hr.isDoubleCovering.2 y.1).trans_ne two_ne_zero)
    have he : r.hom e = y.1 := he
    by_cases h : m.left e = φ.symm (G y.1)
    · exact ⟨e, he, h⟩
    · refine ⟨σ.left e, (IsCover.hom_apply e).trans he, (hmσ e).trans (hq.apply_eq_of_ne
        (fun h' => h h'.symm) ?_)⟩
      rw [hm, he]
      exact hφ' _ y.2.1
  choose s hs hms using hex
  have huniq : ∀ (y : (Opens.map G).obj W) e, r.hom e = y.1 → m.left e = φ.symm (G y.1) → s y = e :=
    fun y e he hme => by
      by_contra h
      refine hq.apply_ne (m.left e) ?_
      rw [← hmσ, hr.apply_eq_of_ne h ((hs y).trans he.symm), hms, hme]
  have hcont : Continuous s := continuous_iff_continuousAt.2 fun y₀ => by
    obtain ⟨ψ, hy₀, hψ⟩ := hr.isDoubleCovering.1.isLocalHomeomorph (s y₀)
    have hy₀' : ψ (s y₀) = y₀.1 := (congrFun hψ _).symm.trans (hs y₀)
    have ht : y₀.1 ∈ ψ.target := hy₀' ▸ ψ.map_source hy₀
    have hval : ContinuousAt (fun y : (Opens.map G).obj W => ψ.symm y.1) y₀ :=
      (ψ.symm.continuousAt ht).comp continuous_subtype_val.continuousAt
    have hψ₀ : ψ.symm y₀.1 = s y₀ := by rw [← hy₀', ψ.left_inv hy₀]
    have h₁ : ∀ᶠ y : (Opens.map G).obj W in 𝓝 y₀, y.1 ∈ ψ.target :=
      continuous_subtype_val.continuousAt.eventually (ψ.open_target.mem_nhds ht)
    have h₂ : ∀ᶠ y : (Opens.map G).obj W in 𝓝 y₀, m.left (ψ.symm y.1) ∈ φ.source := by
      refine (m.left.hom.continuous.continuousAt.comp hval).eventually
        (φ.open_source.mem_nhds ?_)
      change m.left (ψ.symm y₀.1) ∈ φ.source
      rw [hψ₀, hms]
      exact φ.map_target y₀.2.1
    refine hval.congr ((h₁.and h₂).mono fun y hy => ?_)
    have hy' : r.hom (ψ.symm y.1) = y.1 := (congrFun hψ _).trans (ψ.right_inv hy.1)
    refine (huniq y _ hy' ((φ.left_inv hy.2).symm.trans (congrArg φ.symm ?_))).symm
    exact (congrFun hφ _).symm.trans ((hm _).trans (congrArg G hy'))
  have hmem : ∀ y, r.hom (s y) ∈ (Opens.map G).obj W := fun y => (hs y).symm ▸ y.2
  exact ⟨W, inf_le_right, ⟨(congrFun hφ e₀).symm ▸ φ.map_source he₀, hx⟩,
    TopCat.ofHom ⟨fun y => ⟨s y, hmem y⟩, hcont.subtype_mk hmem⟩, hs⟩

end FurtherTheory.LagrangianFloer

end
