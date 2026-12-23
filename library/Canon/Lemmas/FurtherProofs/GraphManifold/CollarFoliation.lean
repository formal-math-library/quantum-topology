/-
Taut foliations of the collar of the torus.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.TorusFunctions
import Canon.Lemmas.FurtherProofs.GraphManifold.TorusMaps

/-!
# Foliations of the collar of the torus

Two functions on the plane that commute with one action of the lattice on the line are joined by a
taut foliation of the product of the torus and an interval, which is a product near both ends.  So
the function at the boundary torus of a foliated space can be chosen.

## Main results

* `IsTorusFunction.comp_gluing`: gluings carry functions on the plane over to such functions.
* `IsTorusFunction.exists_isTautFoliation`: the foliation of the collar.
* `Code.Realises.exists_isTautFoliation_of_range`: another function at the boundary torus.
-/

open Topology Set Function unitInterval

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

variable {ρ : Lattice →* (ℝ ≃o ℝ)} {v w : Fin 2 → ℤ} {f g : (Fin 2 → ℝ) → ℝ}

/-! ### Gluings of the torus -/

/-- The linear map of the plane that induces a gluing of the torus. -/
def Gluing.plane (A : Gluing) : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ :=
  (A.1.map (Int.castRingHom ℝ)).mulVecLin

theorem Gluing.continuous_plane (A : Gluing) : Continuous A.plane :=
  A.plane.continuous_of_finiteDimensional

theorem Gluing.plane_intCast (A : Gluing) (n : Fin 2 → ℤ) :
    A.plane (fun i => (n i : ℝ)) = fun i => ((A.1.mulVec n i : ℤ) : ℝ) :=
  funext fun i => (RingHom.map_mulVec (Int.castRingHom ℝ) A.1 n i).symm

theorem Gluing.torusOfAngles_plane (A : Gluing) (z : Fin 2 → ℝ) :
    torusOfAngles (A.plane z) = A.homeo (torusOfAngles z) := by
  have h : ∀ (m n : ℤ) (s t : ℝ), Circle.exp (2 * Real.pi * (m * s + n * t)) =
      Circle.exp (2 * Real.pi * s) ^ m * Circle.exp (2 * Real.pi * t) ^ n := fun m n s t => by
    rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add]
    congr 1
    ring
  rw [A.homeo_apply, Torus.monomialMap_apply]
  simp [torusOfAngles, Gluing.plane, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← h]

/-- Gluings carry functions on the plane that commute with an action of the lattice over to such
functions. -/
theorem IsTorusFunction.comp_gluing (hf : IsTorusFunction ρ v f) (A : Gluing) :
    IsTorusFunction (ρ.comp A.hom) (A.symm.1.mulVec v) (f ∘ A.plane) where
  continuous := hf.continuous.comp A.continuous_plane
  map_add z n := by
    rw [comp_apply, _root_.map_add, A.plane_intCast, hf.map_add]
    rfl
  strictMono z := by
    have h : A.1.mulVec (A.symm.1.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec]
      simp [Gluing.symm, Matrix.mul_adjugate, A.2]
    simp only [comp_apply, _root_.map_add, map_smul, A.plane_intCast, h]
    exact hf.strictMono _

/-- Gluings carry the heights on the torus over to heights on the torus. -/
theorem IsTorusFunction.sameOrder_homeo (hf : IsTorusFunction ρ v f) (A : Gluing)
    (x : Circle × Circle) :
    SameOrder x (torusHeights f (A.homeo x) ∘ A.homeo) (torusHeights (f ∘ A.plane) x) := by
  obtain ⟨z, rfl⟩ := surjective_torusOfAngles x
  exact ((hf.comp_gluing A).sameOrder_torusHeights hf A.continuous_plane
    (fun w => (A.torusOfAngles_plane w).symm) (.refl _ _)).symm

/-! ### Products near the boundary -/

section Product

variable {X N : Type*} [TopologicalSpace X] [TopologicalSpace N] {H : X → X → ℝ} {E : Set X}

theorem IsProductNear.mono {a : N → X} {k : N → N → ℝ} {E' : Set X} (h : IsProductNear H a k E)
    (hE : E' ⊆ E) : IsProductNear H a k E' := by
  obtain ⟨c, hc, h0, hd, hH⟩ := h
  exact ⟨c, hc, h0, hd.mono_right hE, hH⟩

/-- Other coordinates of the boundary torus. -/
theorem IsProductNear.comp_gluing {a : Circle × Circle → X}
    (h : IsProductNear H a (torusHeights f) E) (hf : IsTorusFunction ρ v f) (A : Gluing) :
    IsProductNear H (a ∘ A.homeo) (torusHeights (f ∘ A.plane)) E := by
  obtain ⟨c, hc, h0, hE, hH⟩ := h
  refine ⟨c ∘ Prod.map A.homeo id, hc.comp (A.homeo.isOpenEmbedding.prodMap .id), fun y => h0 _,
    hE.mono_left (range_comp_subset_range _ _), fun y r hr => ?_⟩
  exact ((hH (A.homeo y) r hr).comp (q := Prod.map A.homeo id) (x := (y, r)) (by fun_prop)).trans
    ((hf.sameOrder_homeo A y).comp (q := Prod.fst) (x := (y, r)) continuousAt_fst)

omit [TopologicalSpace N] in
/-- Away from the seam, parts of the boundary of a piece are parts of the boundary of the glued
space. -/
theorem IsGluedAlong.isProductNear {A B N' Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace N'] [TopologicalSpace Y] {f : A → Y} {g : B → Y} {a : N → A} {b : N → B}
    (hY : IsGluedAlong f g a b) {H : Y → Y → ℝ} {H₁ : A → A → ℝ}
    (hH : ∀ x ∉ range a, SameOrder x (H (f x) ∘ f) (H₁ x)) {a' : N' → A} {k : N' → N' → ℝ}
    {E : Set A} (h : IsProductNear H₁ a' k (range a ∪ E)) :
    IsProductNear H (f ∘ a') k (f '' E) := by
  obtain ⟨c, hc, h0, hE, hH'⟩ := h
  have ha : ∀ p, c p ∉ range a := fun p hp => disjoint_left.1 hE ⟨p, rfl⟩ (.inl hp)
  refine ⟨f ∘ c, hY.isOpenEmbedding_comp hc fun y ⟨p, hp⟩ => ha p ⟨y, hp.symm⟩,
    fun y => congrArg f (h0 y), ?_, fun y r hr => ?_⟩
  · rw [range_comp, disjoint_image_iff hY.left.injective]
    exact hE.mono_right subset_union_right
  · exact ((hH _ (ha _)).comp hc.continuous.continuousAt).trans (hH' y r hr)

end Product

/-! ### The collar -/

/-- **The collar.**  Two functions on the plane that commute with one action of the lattice are
joined by a taut foliation of the product of the torus and the interval. -/
theorem IsTorusFunction.exists_isTautFoliation (hf : IsTorusFunction ρ v f)
    (hg : IsTorusFunction ρ w g) (hfg : (range f ∩ range g).Nonempty) :
    ∃ H : (Circle × Circle) × I → (Circle × Circle) × I → ℝ,
      IsTautFoliation H (range (fun x => (x, 0)) ∪ range fun x => (x, 1)) ∧
        IsProductNear H (fun x => (x, 0)) (torusHeights f) (range fun x => (x, 1)) ∧
          IsProductNear H (fun x => (x, 1)) (torusHeights g) (range fun x => (x, 0)) := by
  obtain ⟨F, hF, hF0, hF1, hFr⟩ := hf.exists_collar hg hfg
  let i : (Circle × Circle) × I → (Circle × Circle) × ℝ := Prod.map id Subtype.val
  have hi : IsEmbedding i := IsEmbedding.id.prodMap .subtypeVal
  -- the inner part of the collar
  have hV : IsOpen ((univ : Set (Circle × Circle)) ×ˢ Ioo (0 : ℝ) 1) := isOpen_univ.prod isOpen_Ioo
  have hiV : IsOpenEmbedding fun p : i ⁻¹' (univ ×ˢ Ioo 0 1) => i p := by
    refine ⟨hi.comp .subtypeVal, ?_⟩
    rw [← image_eq_range, image_preimage_eq_of_subset]
    · exact hV
    · exact fun q hq => ⟨(q.1, ⟨q.2, hq.2.1.le, hq.2.2.le⟩), rfl⟩
  -- the thirds of the interval at its ends
  let κ : CollarHeight → I := fun r => ⟨3⁻¹ * r, by linarith [r.2.1], by linarith [r.2.2]⟩
  have hκ : IsOpenEmbedding κ := by
    refine ⟨.of_comp (by fun_prop) continuous_subtype_val
      ((Homeomorph.mulLeft₀ (3⁻¹ : ℝ) (by norm_num)).isEmbedding.comp .subtypeVal), ?_⟩
    rw [show range κ = {t : I | (t : ℝ) < 3⁻¹} from ?_]
    · exact isOpen_lt continuous_subtype_val continuous_const
    · ext t
      constructor
      · rintro ⟨r, rfl⟩
        show 3⁻¹ * (r : ℝ) < 3⁻¹
        linarith [r.2.2]
      · intro ht
        have ht' : (t : ℝ) < 3⁻¹ := ht
        exact ⟨⟨3 * t, by linarith [t.2.1], by linarith⟩, Subtype.ext (by simp [κ])⟩
  have hκ3 : ∀ r, (κ r : ℝ) ≤ 1 / 3 := fun r => by
    show 3⁻¹ * (r : ℝ) ≤ 1 / 3
    linarith [r.2.2]
  refine ⟨fun p => collarHeights F (i p) ∘ i, ?_, ?_, ?_⟩
  · rintro ⟨x, t⟩ hp
    have ht0 : t ≠ 0 := fun h => hp (.inl ⟨x, Prod.ext rfl h.symm⟩)
    have ht1 : t ≠ 1 := fun h => hp (.inr ⟨x, Prod.ext rfl h.symm⟩)
    obtain ⟨u, hu⟩ := hFr t
    constructor
    · exact (isFoliatedAt_iff_of_isOpen (hV.preimage hi.continuous) hiV (fun p _ => .refl _ _)
        ⟨mem_univ _, unitInterval.pos_iff_ne_zero.2 ht0, unitInterval.lt_one_iff_ne_one.2 ht1⟩).1
          (isFoliatedAt_collarHeights hF hu)
    · obtain ⟨z, rfl⟩ := surjective_torusOfAngles x
      have h1 := hu.self_of_nhds.isUpCurve z
      have h2 : IsUpCurve (fun p => collarHeights F (i p) ∘ i)
          fun s : ℝ => (torusOfAngles (z + s • fun i => (u i : ℝ)), t) :=
        ⟨h1.continuous.prodMk continuous_const, fun s => Prod.ext (h1.periodic s) rfl,
          h1.sameOrder⟩
      have h3 := h2.isTautAt (E := range (fun x => (x, 0)) ∪ range fun x => (x, 1)) ?_ 0
      · simpa using h3
      · rw [disjoint_left]
        rintro _ ⟨s, rfl⟩ (⟨y, hy⟩ | ⟨y, hy⟩)
        exacts [ht0 (congrArg Prod.snd hy).symm, ht1 (congrArg Prod.snd hy).symm]
  · refine ⟨Prod.map id κ, IsOpenEmbedding.id.prodMap hκ, fun y => Prod.ext rfl (Subtype.ext ?_),
      ?_, fun y r _ => .of_eventuallyEq (.of_forall fun q => hF0 _ _ (hκ3 q.2))⟩
    · simp [κ, CollarHeight.zero]
    · rw [disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨y, hy⟩
      have h1 : (1 : ℝ) = κ p.2 := congrArg (fun q : (Circle × Circle) × I => (q.2 : ℝ)) hy
      linarith [hκ3 p.2]
  · refine ⟨Prod.map id (unitInterval.symmHomeomorph ∘ κ), IsOpenEmbedding.id.prodMap
      (unitInterval.symmHomeomorph.isOpenEmbedding.comp hκ), fun y => Prod.ext rfl
        (Subtype.ext ?_), ?_, fun y r _ => .of_eventuallyEq (.of_forall fun q => hF1 _ _ ?_)⟩
    · simp [κ, CollarHeight.zero]
    · rw [disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨y, hy⟩
      have h1 : (0 : ℝ) = 1 - κ p.2 := congrArg (fun q : (Circle × Circle) × I => (q.2 : ℝ)) hy
      linarith [hκ3 p.2]
    · show (1 : ℝ) - κ q.2 ≥ 2 / 3
      linarith [hκ3 q.2]

/-- The foliation of the product of the torus and the line. -/
theorem IsTorusFunction.isFoliatedAt (hf : IsTorusFunction ρ v f) (p : (Circle × Circle) × ℝ) :
    IsFoliatedAt (fun p q => torusHeights f p.1 q.1) p :=
  isFoliatedAt_collarHeights (F := fun q => f q.1) (hf.continuous.comp continuous_fst)
    (.of_forall fun _ => hf)

/-- The foliation of the torus is taut. -/
theorem IsTorusFunction.isTautAt (hf : IsTorusFunction ρ v f) (x : Circle × Circle) :
    IsTautAt (torusHeights f) ∅ x := by
  obtain ⟨z, rfl⟩ := surjective_torusOfAngles x
  simpa using (hf.isUpCurve z).isTautAt (disjoint_empty _) 0

/-- **Another function at the boundary torus.** -/
theorem Code.Realises.exists_isTautFoliation_of_range {s : Code} {M : Type u} [TopologicalSpace M]
    {φ : Circle × Circle → M} (h : s.Realises M φ) {H : M → M → ℝ}
    (hH : IsTautFoliation H (range φ)) (hf : IsTorusFunction ρ v f)
    (hφ : IsProductNear H φ (torusHeights f) ∅) (hg : IsTorusFunction ρ w g)
    (hfg : (range f ∩ range g).Nonempty) :
    ∃ H' : M → M → ℝ, IsTautFoliation H' (range φ) ∧ IsProductNear H' φ (torusHeights g) ∅ := by
  obtain ⟨a, c, hac, hc⟩ := h.exists_collar
  obtain ⟨H₁, hH₁, h0, h1⟩ := hf.exists_isTautFoliation hg hfg
  obtain ⟨H', hH', hor⟩ := hac.symm.exists_isTautFoliation hf.isFoliatedAt hf.isTautAt hH₁ hH h0 hφ
  rw [← range_comp] at hH'
  rw [← show c ∘ (fun x => (x, 1)) = φ from funext hc]
  exact ⟨H', hH', image_empty c ▸ hac.symm.isProductNear hor (h1.mono (union_empty _).le)⟩

end FurtherProofs.GraphManifold
