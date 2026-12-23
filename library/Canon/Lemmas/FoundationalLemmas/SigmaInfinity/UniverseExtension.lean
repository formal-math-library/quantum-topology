import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpaceUniverse
import Canon.Lemmas.InfinityCat.LeftStraighten.BoundaryFill

/-!
# Left families over a boundary with a trivialised vertex

A left family over the boundary of a simplex with a map from a constant family at a space that
is bijective over the vertex `0` extends, with the map, to the whole simplex: the space over the
last vertex receives the maps along the boundary, and these extend over the simplex since they
are classified by the transports along the chains out of `0`.

## Main results

* `FoundationalLemmas.SigmaInfinity.exists_family_extension`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat.LeftStraighten
open SSet.stdSimplex (isTerminalObj₀)

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

variable {m : ℕ} {X : SSet.{u}}

/-- A product with a left fibration is a left fibration. -/
theorem leftFibrations_whiskerRight {A B : SSet.{u}} {f : A ⟶ B} (hf : SSet.leftFibrations f)
    (K : SSet.{u}) : SSet.leftFibrations (f ▷ K) := by
  intro M N i hi
  refine ⟨fun {a b} sq => ?_⟩
  have := hf i hi
  have sq' : CommSq (a ≫ fst A K) i f (b ≫ fst B K) :=
    ⟨by rw [Category.assoc, ← whiskerRight_fst f, ← Category.assoc, sq.w, Category.assoc]⟩
  refine ⟨⟨⟨lift sq'.lift (b ≫ snd B K), ?_, ?_⟩⟩⟩
  · ext : 1
    · rw [Category.assoc, lift_fst, sq'.fac_left]
    · rw [Category.assoc, lift_snd, ← Category.assoc, ← sq.w, Category.assoc, whiskerRight_snd]
  · ext : 1
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, sq'.fac_right]
    · rw [Category.assoc, whiskerRight_snd, lift_snd]

/-- The largest elements of a chain in the boundary form a simplex in the boundary. -/
theorem maxMap_mem_boundary {d : SimplexCategoryᵒᵖ} {I : (out.{u} (0 : Fin (m + 2))).obj d}
    (hI : I ∈ (out.boundary (m + 1)).obj d) :
    (out.maxMap 0).app d I ∈ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj d := by
  obtain ⟨⟨t, τ⟩, rfl⟩ : ∃ z, (out.succIso m).inv.app d z = I :=
    ⟨(out.succIso m).hom.app d I,
      congrArg (fun φ : out.{u} (0 : Fin (m + 2)) ⟶ out 0 => φ.app d I)
        (out.succIso m).hom_inv_id⟩
  rw [out.boundary_succ] at hI
  have h : (t, τ) ∈ ((out.boundary m).unionProd
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d := by
    have e : (out.succIso m).hom.app d ((out.succIso m).inv.app d (t, τ)) = (t, τ) :=
      congrArg (fun φ : out (0 : Fin (m + 1)) ⊗ Δ[1] ⟶ out 0 ⊗ Δ[1] => φ.app d (t, τ))
        (out.succIso m).inv_hom_id
    exact e ▸ hI
  obtain ⟨k, hk⟩ : ∃ k, ∀ j, out.maxHom ((out.succIso m).inv.app d (t, τ)) j ≠ k := by
    obtain hτ | ht := (Subcomplex.mem_unionProd_iff _ _ _).1 h
    · change τ ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d at hτ
      obtain hτ | hτ := (mem_boundary_one_iff_mem_face _).1 hτ
      · obtain rfl := eq_const_of_mem_face hτ
        exact ⟨Fin.last (m + 1), fun j =>
          (out.maxHom_succIso_inv_zero t j).trans_ne (Fin.castSucc_ne_last _)⟩
      · refine ⟨0, fun j => ?_⟩
        rw [out.maxHom_succIso_inv_one t τ j ((mem_face_singleton_iff _ _).1 hτ j)]
        exact Fin.succ_ne_zero (Fin.last m)
    · exact (out.exists_maxHom_succIso_inv_ne t ht τ).imp fun _ h => h.2
  exact fun hs => (hs k).elim hk

/-- The map on boundaries given by the largest elements of chains. -/
def maxMapBoundary (m : ℕ) :
    (out.boundary (m + 1) : SSet.{u}) ⟶ (∂Δ[m + 1] : SSet.{u}) :=
  Subcomplex.lift ((out.boundary (m + 1)).ι ≫ out.maxMap 0) (by
    rintro d _ ⟨I, rfl⟩
    exact maxMap_mem_boundary I.2)

/-- Over the boundary of a simplex, maps out of a constant family into a left family that are
bijective over `0` extend, with the family, to the simplex. -/
theorem exists_family_extension_point
    (hX : SSet.leftFibrations (isTerminalObj₀.from X))
    (e' : Family ((Δ[0] : SSet.{u}) ⊗ (∂Δ[m + 1] : SSet.{u}))) (he' : e'.IsLeft)
    (s : X ⊗ (∂Δ[m + 1] : SSet.{u}) ⟶ e'.total)
    (hs : s ≫ e'.proj = lift (isTerminalObj₀.from _) (snd _ _))
    (hbij : ∀ {d : SimplexCategoryᵒᵖ} (t : e'.total.obj d),
      t.1.2.1 = stdSimplex.const (m + 1) 0 d →
        ∃! x, ∀ h, s.app d (x, ⟨stdSimplex.const (m + 1) 0 d, h⟩) = t) :
    ∃ (e : Family ((Δ[0] : SSet.{u}) ⊗ Δ[m + 1]))
      (h : e.pull ((Δ[0] : SSet.{u}) ◁ ∂Δ[m + 1].ι) = e'), e.IsLeft ∧
      ∃ ζ : X ⊗ Δ[m + 1] ⟶ e.total,
        ζ ≫ e.proj = lift (isTerminalObj₀.from _) (snd _ _) ∧
        (X ◁ ∂Δ[m + 1].ι) ≫ ζ = s ≫ eqToHom (congrArg Family.total h.symm) ≫
          e.pullMap ((Δ[0] : SSet.{u}) ◁ ∂Δ[m + 1].ι) := by
  let f : X ⟶ Δ[0] := isTerminalObj₀.from X
  have hs' : s ≫ e'.proj ≫ (Δ[0] : SSet.{u}) ◁ ∂Δ[m + 1].ι =
      f ⊗ₘ ∂Δ[m + 1].ι := by
    rw [reassoc_of% hs]
    ext : 1
    · exact isTerminalObj₀.hom_ext _ _
    · simp
  let b : X ⊗ (out.boundary (m + 1) : SSet.{u}) ⟶ e'.total := (X ◁ maxMapBoundary m) ≫ s
  have hb : b ≫ e'.proj ≫ (Δ[0] : SSet.{u}) ◁ ∂Δ[m + 1].ι =
      f ⊗ₘ ((out.boundary (m + 1)).ι ≫ out.maxMap 0) := by
    rw [Category.assoc, hs']
    rfl
  have hbij' : ∀ {d : SimplexCategoryᵒᵖ} (t : e'.total.obj d),
      t.1.2.1 = stdSimplex.const (m + 1) 0 d →
        ∃! x, ∀ h, b.app d (x, ⟨out.single 0 d, h⟩) = t := fun {d} t ht => by
    have hsingle : out.single.{u} (0 : Fin (m + 2)) d ∈ (out.boundary (m + 1)).obj d :=
      out.mem_boundary_of_maxMap_mem_lastFace ((mem_lastFace_iff _).2 fun l => by
        rw [out.maxMap_single]
        exact (Fin.succ_ne_zero (Fin.last m)).symm)
    have hμ : ∀ x, ∀ h h', b.app d (x, ⟨out.single 0 d, h⟩) =
        s.app d (x, ⟨stdSimplex.const (m + 1) 0 d, h'⟩) := fun x _ _ =>
      congrArg (s.app d) (Prod.ext rfl (Subtype.ext (out.maxMap_single 0)))
    have hc : stdSimplex.const (m + 1) 0 d ∈
        (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj d :=
      ht ▸ t.1.2.2
    obtain ⟨x, hx, hu⟩ := hbij t ht
    exact ⟨x, fun h => (hμ x h hc).trans (hx hc),
      fun x' hx' => hu x' fun h' => (hμ x' hsingle h').symm.trans (hx' hsingle)⟩
  obtain ⟨A, hA, hAlast, w, hw, hwb⟩ := exists_lastFibreComparison e' he' f b hb hbij'
  -- the maps along the boundary extend over the simplex
  let p : X ⊗ Δ[m + 1] ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[m + 1] := f ▷ Δ[m + 1]
  have hp : SSet.leftFibrations p := leftFibrations_whiskerRight hX _
  have hζbij : ∀ {d : SimplexCategoryᵒᵖ} (t : (X ⊗ Δ[m + 1]).obj d),
      (p.app d t).2 = stdSimplex.const (m + 1) 0 d →
      ∃! x, (X ◁ out.maxMap 0).app d (x, out.single 0 d) = t := fun {d} t ht =>
    ⟨t.1, Prod.ext rfl ((out.maxMap_single 0).trans ht.symm),
      fun x hx => congrArg Prod.fst hx⟩
  have key := mapsClassified_transport (he'.pull (lift (𝟙 _) (SSet.const (lastInBoundary m))))
    hp (f := f) (X ◁ out.maxMap 0) rfl hζbij
  let Eb := (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).preimage (p ≫ snd _ _)
  let U := Eb.unionProd (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
  have hU : Subcomplex.range (U.ι ≫ fst _ _ ≫ snd _ _) ≤
      (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex) := by
    rintro d _ ⟨⟨z, hz⟩, rfl⟩
    obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 hz
    · exact h.elim
    · exact h
  obtain ⟨g, -, hg, -⟩ := key Δ[0] ⊥
    (lift (U.ι ≫ fst _ _ ≫ fst _ _) (Subcomplex.lift _ hU) ≫ s ≫ A) (fst _ _ ≫ w)
    (isTerminalObj₀.hom_ext _ _) (isTerminalObj₀.hom_ext _ _)
    (fun d z hz hz' => by
      obtain ⟨⟨x, I⟩, o⟩ := z
      obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 hz
      · exact h.elim
      · exact congrArg (fun φ : X ⊗ (out.boundary (m + 1) : SSet.{u}) ⟶ _ =>
          φ.app d (x, ⟨I, h⟩)) hwb)
  let g' : X ⊗ Δ[m + 1] ⟶ (lastFibre e').total := lift (𝟙 _) (isTerminalObj₀.from _) ≫ g
  have hg' : (X ◁ ∂Δ[m + 1].ι) ≫ g' = s ≫ A := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => ?_
    let o : (Δ[0] : SSet.{u}).obj d := (isTerminalObj₀.from (X ⊗ Δ[m + 1])).app d (x, y.1)
    exact congrArg (fun φ : (U : SSet.{u}) ⟶ _ => φ.app d
      ⟨((x, y.1), o), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr y.2)⟩) hg
  -- the cylinder on these maps
  obtain ⟨fH, hfH⟩ := exists_fillHom e' A hA
  let π' : e'.total ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[m + 1] := e'.proj ≫ Δ[0] ◁ ∂Δ[m + 1].ι
  obtain ⟨i, hi, hia, hib⟩ := exists_fillMap e' A hfH π' A
    (isTerminalObj₀.hom_ext _ _) (Subcomplex.ι _) rfl rfl
  have hib' : ∀ {d} (t : e'.total.obj d) (ht : i.app d t ∈ (Family.cylinderZero fH).obj d),
      (e'.pullMap _).app d ((Family.cylinderBase fH).app d ⟨_, ht⟩) = t := fun {d} t ht => by
    have e : (i.app d t).1 = π'.app d t :=
      congrArg (fun φ : e'.total ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[m + 1] => φ.app d t) hi
    exact hib t (show π'.app d t ∈ (Family.zeroPart (lastIndicator _ m)).obj d from e ▸ ht) ht
  obtain ⟨θ, hθ, hθb⟩ := exists_bijective_hom e' A hAlast i hi hia hib'
  let K₀ := (Family.zeroPart (lastIndicator (Δ[0] : SSet.{u}) m)).preimage p
  have hK₀ : Subcomplex.range (K₀.ι ≫ snd _ _) ≤
      (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex) := by
    rintro d _ ⟨z, rfl⟩ h
    obtain ⟨l, hl⟩ := h (Fin.last (m + 1))
    exact (mem_lastFace_iff _).1 ((mem_zeroPart_lastIndicator_iff (p.app d z.1)).1 z.2) l hl
  let toB : (K₀ : SSet.{u}) ⟶ X ⊗ (∂Δ[m + 1] : SSet.{u}) :=
    lift (K₀.ι ≫ fst _ _) (Subcomplex.lift (K₀.ι ≫ snd _ _) hK₀)
  have htoB : toB ≫ (X ◁ ∂Δ[m + 1].ι) = K₀.ι := rfl
  obtain ⟨κ, hκ, hκa, hκb⟩ := exists_fillMap e' A hfH p g' (isTerminalObj₀.hom_ext _ _) (toB ≫ s)
    (by rw [Category.assoc, hs']; rfl)
    (by rw [Category.assoc, ← hg', reassoc_of% htoB])
  have hsκ : s ≫ i = (X ◁ ∂Δ[m + 1].ι) ≫ κ := by
    refine fill_hom_ext e' ?_ ?_ fun {d} xy h₁ h₂ => ?_
    · rw [Category.assoc, hi, Category.assoc, hκ]
      exact hs'
    · rw [Category.assoc, hia, Category.assoc, hκa, hg']
    · obtain ⟨x, y⟩ := xy
      have e : (κ.app d (x, y.1)).1 = p.app d (x, y.1) :=
        congrArg (fun φ : X ⊗ Δ[m + 1] ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[m + 1] =>
          φ.app d (x, y.1)) hκ
      have h : p.app d (x, y.1) ∈ (Family.zeroPart (lastIndicator _ m)).obj d := e ▸ h₂
      exact (hib' (s.app d (x, y)) h₁).trans (hκb (x, y.1) h h₂).symm
  have := SSet.mono_whiskerLeft X (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι
  have := SSet.mono_whiskerLeft (Δ[0] : SSet.{u})
    (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι
  obtain ⟨E, hE, hEleft, hlift⟩ :=
    Family.exists_extension ((Δ[0] : SSet.{u}) ◁ ∂Δ[m + 1].ι) he'
      ((he'.pull _).cylinder ((he'.pull _).pull _) fH) θ hθb
  obtain ⟨ζ, hζ, hζb⟩ := hlift (X ◁ ∂Δ[m + 1].ι) κ s (by rw [hθ, hsκ])
  refine ⟨E, hE, hEleft, ζ, ?_, hζb⟩
  rw [hζ, hκ]
  ext : 1
  · exact isTerminalObj₀.hom_ext _ _
  · simp [p]

/-- Over the boundary of a simplex, maps out of a constant family into a left family that are
bijective over `0` extend to the simplex, with the same members over the boundary. -/
theorem exists_family_extension (hX : SSet.leftFibrations (isTerminalObj₀.from X))
    (E : Family (∂Δ[m + 1] : SSet.{u})) (hE : E.IsLeft)
    (s : X ⊗ (∂Δ[m + 1] : SSet.{u}) ⟶ E.total) (hs : s ≫ E.proj = snd _ _)
    (hbij : ∀ {d : SimplexCategoryᵒᵖ} (t : E.total.obj d),
      t.1.1 = stdSimplex.const (m + 1) 0 d →
        ∃! x, ∀ h, s.app d (x, ⟨stdSimplex.const (m + 1) 0 d, h⟩) = t) :
    ∃ E₁ : Family (Δ[m + 1] : SSet.{u}), E₁.IsLeft ∧ E₁.pull ∂Δ[m + 1].ι = E ∧
      ∃ ζ : X ⊗ Δ[m + 1] ⟶ E₁.total, ζ ≫ E₁.proj = snd _ _ ∧
        ∀ {d : SimplexCategoryᵒᵖ} (z : (X ⊗ (∂Δ[m + 1] : SSet.{u})).obj d),
          HEq (ζ.app d ((X ◁ ∂Δ[m + 1].ι).app d z)).2 (s.app d z).2 := by
  let q : (Δ[0] : SSet.{u}) ⊗ (∂Δ[m + 1] : SSet.{u}) ⟶ (∂Δ[m + 1] : SSet.{u}) := snd _ _
  let j : (Δ[m + 1] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[m + 1] :=
    lift (isTerminalObj₀.from _) (𝟙 _)
  let s' : X ⊗ (∂Δ[m + 1] : SSet.{u}) ⟶ (E.pull q).total :=
    E.pullLift q (lift (isTerminalObj₀.from _) (snd _ _)) s (by rw [hs, lift_snd])
  have hs' : ∀ {d} (z : (X ⊗ (∂Δ[m + 1] : SSet.{u})).obj d),
      HEq (s'.app d z).2 (s.app d z).2 := fun {d} z => transport_heq E (congrArg
        (fun φ : X ⊗ (∂Δ[m + 1] : SSet.{u}) ⟶ (∂Δ[m + 1] : SSet.{u}) => φ.app d z) hs) _
  obtain ⟨e, he, heL, ζ, hζ, hζs⟩ :=
    exists_family_extension_point hX (E.pull q) (hE.pull q) s'
    (Family.pullLift_proj _ _ _ _ _) fun {d} t ht => by
      obtain ⟨x, hx, hu⟩ := hbij ((E.pullMap q).app d t) ht
      refine ⟨x, fun h => ?_, fun x' hx' => hu x' fun h => ?_⟩
      · refine E.pull_total_ext q ?_ ?_
        · exact Prod.ext (out.stdSimplex_ext fun _ => Subsingleton.elim (α := Fin 1) _ _)
            (Subtype.ext ht.symm)
        · exact (congrArg (fun φ : X ⊗ (∂Δ[m + 1] : SSet.{u}) ⟶ E.total =>
              φ.app d (x, ⟨_, h⟩))
            (E.pullLift_pullMap q _ s _)).trans (hx h)
      · exact (congrArg (fun φ : X ⊗ (∂Δ[m + 1] : SSet.{u}) ⟶ E.total =>
            φ.app d (x', ⟨_, h⟩))
          (E.pullLift_pullMap q _ s _)).symm.trans (congrArg ((E.pullMap q).app d) (hx' h))
  have hw : ζ ≫ e.proj = snd X Δ[m + 1] ≫ j := by
    rw [hζ]
    ext : 1
    · exact isTerminalObj₀.hom_ext _ _
    · rw [lift_snd, Category.assoc, lift_snd, Category.comp_id]
  refine ⟨e.pull j, heL.pull j, congrArg (fun F => Family.pull F
      (lift (isTerminalObj₀.from (∂Δ[m + 1] : SSet.{u})) (𝟙 _))) he,
    e.pullLift j (snd _ _) ζ hw, Family.pullLift_proj _ _ _ _ _, fun {d} z => ?_⟩
  refine ((transport_heq e (congrArg (fun φ : X ⊗ Δ[m + 1] ⟶ Δ[0] ⊗ Δ[m + 1] =>
    φ.app d ((X ◁ ∂Δ[m + 1].ι).app d z)) hw) _).trans ?_).trans (hs' z)
  have h : ζ.app d ((X ◁ ∂Δ[m + 1].ι).app d z) =
      (e.pullMap _).app d ((eqToHom (congrArg Family.total he.symm)).app d (s'.app d z)) :=
    congrArg (fun φ : X ⊗ (∂Δ[m + 1] : SSet.{u}) ⟶ e.total => φ.app d z) hζs
  exact (congr_arg_heq (fun t : e.total.obj d => t.2) h).trans (eqToHom_total_app he.symm _).2

end FoundationalLemmas.SigmaInfinity
