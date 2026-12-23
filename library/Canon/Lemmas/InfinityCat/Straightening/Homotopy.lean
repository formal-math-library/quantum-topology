import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.LeftStraighten.Cube.Basic
import Canon.Lemmas.InfinityCat.Straightening.Basic
import Canon.Lemmas.InfinityCat.Straightening.VerticalTransport

/-!
# Vertical homotopies

A vertical homotopy for a coCartesian fibration `q` is a homotopy over the constant homotopy of a
map to the base whose components are coCartesian, that is invertible in the fibres.  Such
homotopies extend from either end along monomorphisms, maps connected by one preserve the same
coCartesian edges, and two of them with a common end give one between the other ends, relative to
a prescribed one on a simplicial subset.

## Main definitions and results

* `InfinityCat.Straightening.IsVerticalHomotopy`
* `InfinityCat.Straightening.IsVerticalHomotopy.extend_zero`,
  `InfinityCat.Straightening.IsVerticalHomotopy.extend_one`
* `InfinityCat.Straightening.endsDesc`: maps on a simplicial subset times `Δ[1]` and on both
  ends glue.
* `InfinityCat.Straightening.exists_square`: the square of two homotopies with a common end.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.Straightening

variable {Z L Y T W B : SSet.{u}} {q : Y ⟶ T}

/-- A homotopy over the constant homotopy of `b` with coCartesian components. -/
structure IsVerticalHomotopy (q : Y ⟶ T) (b : Z ⟶ T) (H : Z ⊗ Δ[1] ⟶ Y) : Prop where
  /-- The homotopy lies over the constant homotopy. -/
  comp_eq : H ≫ q = fst _ _ ≫ b
  /-- The components are coCartesian. -/
  component : ∀ z : Z _⦋0⦌, IsCoCartesianEdge q
    (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ H))

namespace IsVerticalHomotopy

variable {b : Z ⟶ T} {H : Z ⊗ Δ[1] ⟶ Y}

/-- Vertical homotopies are kept by maps of their domains. -/
theorem whiskerRight (h : IsVerticalHomotopy q b H) {Z' : SSet.{u}} (f : Z' ⟶ Z) :
    IsVerticalHomotopy q (f ≫ b) (f ▷ Δ[1] ≫ H) where
  comp_eq := by rw [Category.assoc, h.comp_eq, whiskerRight_fst_assoc]
  component z := by
    rw [lift_whiskerRight_assoc, const_comp]
    exact h.component _

/-- The beginning of a vertical homotopy lies over its map to the base. -/
theorem ι₀_comp (h : IsVerticalHomotopy q b H) : (ι₀ ≫ H) ≫ q = b := by
  rw [Category.assoc, h.comp_eq, ι₀_fst_assoc]

/-- The end of a vertical homotopy lies over its map to the base. -/
theorem ι₁_comp (h : IsVerticalHomotopy q b H) : (ι₁ ≫ H) ≫ q = b := by
  rw [Category.assoc, h.comp_eq, ι₁_fst_assoc]

/-- Vertical homotopies extend from their beginning along monomorphisms. -/
theorem extend_zero (hq : IsCoCartesianFibration q) {A : SSet.{u}} (i : A ⟶ Z) [Mono i]
    (a : Z ⟶ Y) (g : A ⊗ Δ[1] ⟶ Y) (hg : IsVerticalHomotopy q (i ≫ a ≫ q) g)
    (hg₀ : ι₀ ≫ g = i ≫ a) :
    ∃ G, IsVerticalHomotopy q (a ≫ q) G ∧ i ▷ Δ[1] ≫ G = g ∧ ι₀ ≫ G = a := by
  obtain ⟨G, hG, hGi, hG₀, hGe⟩ := hq.exists_coCartesian_homotopy_of_mono i a (fst _ _ ≫ a ≫ q) g
    (by rw [ι₀_fst_assoc]) (by rw [hg.comp_eq, whiskerRight_fst_assoc]) hg₀ hg.component
  exact ⟨G, ⟨hG, hGe⟩, hGi, hG₀⟩

/-- Vertical homotopies extend from their end along monomorphisms. -/
theorem extend_one (hq : IsCoCartesianFibration q) {A : SSet.{u}} (i : A ⟶ Z) [Mono i]
    (a : Z ⟶ Y) (g : A ⊗ Δ[1] ⟶ Y) (hg : IsVerticalHomotopy q (i ≫ a ≫ q) g)
    (hg₁ : ι₁ ≫ g = i ≫ a) :
    ∃ G, IsVerticalHomotopy q (a ≫ q) G ∧ i ▷ Δ[1] ≫ G = g ∧ ι₁ ≫ G = a := by
  obtain ⟨G, hG, hGi, hG₁, hGe⟩ :=
    exists_vertical_homotopy_one_of_mono hq i a g hg.comp_eq hg₁ hg.component
  exact ⟨G, ⟨hG, hGe⟩, hGi, hG₁⟩

/-- The two ends of a vertical homotopy preserve the same coCartesian edges. -/
theorem preserves_iff (hq : IsCoCartesianFibration q) {W K : SSet.{u}} {w : W ⟶ B}
    {b : W ⊗ K ⟶ T} {H : (W ⊗ K) ⊗ Δ[1] ⟶ Y} (h : IsVerticalHomotopy q b H) :
    PreservesCoCartesian w q (ι₀ ≫ H) ↔ PreservesCoCartesian w q (ι₁ ≫ H) :=
  forall_congr' fun z ↦ imp_congr_right fun _ ↦
    isCoCartesianEdge_iff_of_verticalHomotopy hq H b h.comp_eq h.component z

end IsVerticalHomotopy

/-! ### Gluing on a simplicial subset and the two ends -/

section Ends

/-- The end `0` lies in the union with both ends. -/
theorem range_ι₀_le_unionProd (A : Z.Subcomplex) :
    Subcomplex.range (ι₀ : Z ⟶ Z ⊗ Δ[1]) ≤ A.unionProd ∂Δ[1] := by
  rintro d _ ⟨z, rfl⟩
  induction d using Opposite.rec with | _ d =>
  induction d using SimplexCategory.rec with | _ m =>
  exact (Subcomplex.mem_unionProd_iff _ _ _).2
    (Or.inl (subsetCube.mem_boundary_one_iff.2 (Or.inl (ι₀_app_snd_apply z _))))

/-- The end `1` lies in the union with both ends. -/
theorem range_ι₁_le_unionProd (A : Z.Subcomplex) :
    Subcomplex.range (ι₁ : Z ⟶ Z ⊗ Δ[1]) ≤ A.unionProd ∂Δ[1] := by
  rintro d _ ⟨z, rfl⟩
  induction d using Opposite.rec with | _ d =>
  induction d using SimplexCategory.rec with | _ m =>
  exact (Subcomplex.mem_unionProd_iff _ _ _).2
    (Or.inl (subsetCube.mem_boundary_one_iff.2 (Or.inr (ι₁_app_snd_apply z _))))

variable {A : Z.Subcomplex} (f : ((A : SSet.{u}) ⊗ Δ[1]) ⊗ L ⟶ Y) (g₀ g₁ : Z ⊗ L ⟶ Y)

/-- The values of the map given by `f` on `A ⊗ Δ[1]` and by `g₀`, `g₁` on the ends. -/
noncomputable def endsValue {d : SimplexCategoryᵒᵖ} (z : Z.obj d) (t : (Δ[1] : SSet.{u}).obj d)
    (l : L.obj d) : Y.obj d :=
  open Classical in
  if h : z ∈ A.obj d then f.app d ((⟨z, h⟩, t), l)
  else if (stdSimplex.objEquiv t).toOrderHom 0 = 1 then g₁.app d (z, l) else g₀.app d (z, l)

variable {f g₀ g₁}

/-- On the simplicial subset the value is that of `f`. -/
theorem endsValue_of_mem {d : SimplexCategoryᵒᵖ} {z : Z.obj d} (h : z ∈ A.obj d)
    (t : (Δ[1] : SSet.{u}).obj d) (l : L.obj d) :
    endsValue f g₀ g₁ z t l = f.app d ((⟨z, h⟩, t), l) :=
  dif_pos h

/-- A simplex of the interval with last vertex `0` is constant. -/
theorem eq_ι₀_snd {d : SimplexCategoryᵒᵖ} (z : Z.obj d) {t : (Δ[1] : SSet.{u}).obj d}
    (h : (stdSimplex.objEquiv t).toOrderHom (Fin.last _) = 0) :
    t = ((ι₀ : Z ⟶ Z ⊗ Δ[1]).app d z).2 := by
  induction d using Opposite.rec with | _ d =>
  induction d using SimplexCategory.rec with | _ m =>
  refine stdSimplex.ext _ _ fun k ↦ ?_
  refine Eq.trans ?_ (ι₀_app_snd_apply z k).symm
  exact le_antisymm ((((stdSimplex.objEquiv t).toOrderHom.monotone (Fin.le_last k)).trans h.le))
    (Fin.zero_le _)

/-- A simplex of the interval with first vertex `1` is constant. -/
theorem eq_ι₁_snd {d : SimplexCategoryᵒᵖ} (z : Z.obj d) {t : (Δ[1] : SSet.{u}).obj d}
    (h : (stdSimplex.objEquiv t).toOrderHom 0 = 1) :
    t = ((ι₁ : Z ⟶ Z ⊗ Δ[1]).app d z).2 := by
  induction d using Opposite.rec with | _ d =>
  induction d using SimplexCategory.rec with | _ m =>
  refine stdSimplex.ext _ _ fun k ↦ ?_
  refine Eq.trans ?_ (ι₁_app_snd_apply z k).symm
  exact le_antisymm (Fin.le_last _)
    (h.ge.trans ((stdSimplex.objEquiv t).toOrderHom.monotone (Fin.zero_le k)))

variable (h₀ : (ι₀ : (A : SSet.{u}) ⟶ _) ▷ L ≫ f = A.ι ▷ L ≫ g₀)
  (h₁ : (ι₁ : (A : SSet.{u}) ⟶ _) ▷ L ≫ f = A.ι ▷ L ≫ g₁)

include h₀ in
/-- Over the end `0` the value is that of `g₀`. -/
theorem endsValue_zero {d : SimplexCategoryᵒᵖ} (z : Z.obj d) {t : (Δ[1] : SSet.{u}).obj d}
    (h : (stdSimplex.objEquiv t).toOrderHom (Fin.last _) = 0) (l : L.obj d) :
    endsValue f g₀ g₁ z t l = g₀.app d (z, l) := by
  by_cases hz : z ∈ A.obj d
  · rw [endsValue_of_mem hz, eq_ι₀_snd (Z := (A : SSet.{u})) ⟨z, hz⟩ h]
    exact congrArg (fun φ : (A : SSet.{u}) ⊗ L ⟶ Y ↦ φ.app d (⟨z, hz⟩, l)) h₀
  · refine (dif_neg hz).trans (if_neg fun h' ↦ ?_)
    have := (stdSimplex.objEquiv t).toOrderHom.monotone (Fin.zero_le (Fin.last _))
    rw [h, h'] at this
    exact absurd this (by decide)

include h₁ in
/-- Over the end `1` the value is that of `g₁`. -/
theorem endsValue_one {d : SimplexCategoryᵒᵖ} (z : Z.obj d) {t : (Δ[1] : SSet.{u}).obj d}
    (h : (stdSimplex.objEquiv t).toOrderHom 0 = 1) (l : L.obj d) :
    endsValue f g₀ g₁ z t l = g₁.app d (z, l) := by
  by_cases hz : z ∈ A.obj d
  · rw [endsValue_of_mem hz, eq_ι₁_snd (Z := (A : SSet.{u})) ⟨z, hz⟩ h]
    exact congrArg (fun φ : (A : SSet.{u}) ⊗ L ⟶ Y ↦ φ.app d (⟨z, hz⟩, l)) h₁
  · exact (dif_neg hz).trans (if_pos h)

/-- The map on the union of a simplicial subset times the interval and the two ends, times `L`,
given by compatible maps on the pieces. -/
noncomputable def endsDesc : (A.unionProd ∂Δ[1] : SSet.{u}) ⊗ L ⟶ Y where
  app d := ↾fun x ↦ endsValue f g₀ g₁ x.1.1.1 x.1.1.2 x.2
  naturality d d' θ := ConcreteCategory.hom_ext _ _ <| by
    rintro ⟨⟨⟨z, t⟩, hx⟩, l⟩
    change endsValue f g₀ g₁ (Z.map θ z) ((Δ[1] : SSet.{u}).map θ t) (L.map θ l) =
      Y.map θ (endsValue f g₀ g₁ z t l)
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with ht | hz
    · rcases subsetCube.mem_boundary_one_iff.1 ht with ht | ht
      · rw [endsValue_zero h₀ z ht l, endsValue_zero h₀ (Z.map θ z) (le_antisymm
          (((stdSimplex.objEquiv t).toOrderHom.monotone (Fin.le_last _)).trans ht.le)
          (Fin.zero_le _)) (L.map θ l)]
        exact ConcreteCategory.congr_hom (g₀.naturality θ) ((z, l) : (Z ⊗ L).obj d)
      · rw [endsValue_one h₁ z ht l, endsValue_one h₁ (Z.map θ z) (le_antisymm (Fin.le_last _)
          (ht.ge.trans ((stdSimplex.objEquiv t).toOrderHom.monotone (Fin.zero_le _))))
          (L.map θ l)]
        exact ConcreteCategory.congr_hom (g₁.naturality θ) ((z, l) : (Z ⊗ L).obj d)
    · rw [endsValue_of_mem hz, endsValue_of_mem (A.map θ hz)]
      exact ConcreteCategory.congr_hom (f.naturality θ)
        (((⟨z, hz⟩, t), l) : (((A : SSet.{u}) ⊗ Δ[1]) ⊗ L).obj d)

/-- The part on the simplicial subset of a glued map. -/
@[reassoc (attr := simp)]
theorem side_endsDesc :
    Subcomplex.unionProd.ι₂ A ∂Δ[1] ▷ L ≫ endsDesc h₀ h₁ = f := by
  ext d ⟨⟨⟨z, hz⟩, t⟩, l⟩
  exact endsValue_of_mem hz t l

/-- The end `0` of a glued map. -/
theorem zero_endsDesc :
    Subcomplex.lift (ι₀ : Z ⟶ _) (range_ι₀_le_unionProd A) ▷ L ≫ endsDesc h₀ h₁ = g₀ := by
  ext d ⟨z, l⟩
  induction d using Opposite.rec with | _ d =>
  induction d using SimplexCategory.rec with | _ m =>
  exact endsValue_zero h₀ z (ι₀_app_snd_apply z _) l

/-- The end `1` of a glued map. -/
theorem one_endsDesc :
    Subcomplex.lift (ι₁ : Z ⟶ _) (range_ι₁_le_unionProd A) ▷ L ≫ endsDesc h₀ h₁ = g₁ := by
  ext d ⟨z, l⟩
  induction d using Opposite.rec with | _ d =>
  induction d using SimplexCategory.rec with | _ m =>
  exact endsValue_one h₁ z (ι₁_app_snd_apply z _) l

end Ends

/-- A glued homotopy on a simplicial subset times the interval and the two ends is vertical when
its pieces are. -/
theorem isVerticalHomotopy_endsDesc {A : Z.Subcomplex} {b : Z ⊗ Δ[1] ⟶ T}
    {f : ((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y} {g₀ g₁ : Z ⊗ Δ[1] ⟶ Y}
    (h₀ : (ι₀ : (A : SSet.{u}) ⟶ _) ▷ Δ[1] ≫ f = A.ι ▷ Δ[1] ≫ g₀)
    (h₁ : (ι₁ : (A : SSet.{u}) ⟶ _) ▷ Δ[1] ≫ f = A.ι ▷ Δ[1] ≫ g₁)
    (hf : IsVerticalHomotopy q (A.ι ▷ Δ[1] ≫ b) f) (hg₀ : IsVerticalHomotopy q (ι₀ ≫ b) g₀)
    (hg₁ : IsVerticalHomotopy q (ι₁ ≫ b) g₁) :
    IsVerticalHomotopy q ((A.unionProd ∂Δ[1]).ι ≫ b) (endsDesc h₀ h₁) where
  comp_eq := by
    ext d ⟨⟨⟨z, t⟩, hx⟩, l⟩
    change q.app d (endsValue f g₀ g₁ z t l) = b.app d (z, t)
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with ht | hz
    · rcases subsetCube.mem_boundary_one_iff.1 ht with ht | ht
      · rw [endsValue_zero h₀ z ht l]
        obtain rfl := eq_ι₀_snd (t := t) z ht
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hg₀.comp_eq d)
          ((z, l) : (Z ⊗ Δ[1]).obj d)
      · rw [endsValue_one h₁ z ht l]
        obtain rfl := eq_ι₁_snd (t := t) z ht
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hg₁.comp_eq d)
          ((z, l) : (Z ⊗ Δ[1]).obj d)
    · rw [endsValue_of_mem hz]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hf.comp_eq d)
        (((⟨z, hz⟩, t), l) : (((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]).obj d)
  component := by
    rintro ⟨⟨z, t⟩, hx⟩
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with ht | hz
    · rcases subsetCube.mem_boundary_one_iff.1 ht with ht | ht
      · have h := hg₀.component z
        rw [← zero_endsDesc h₀ h₁, lift_whiskerRight_assoc, const_comp] at h
        refine (congrArg (fun x ↦ IsCoCartesianEdge q (SSet.yonedaEquiv
          (lift (SSet.const x) (𝟙 Δ[1]) ≫ endsDesc h₀ h₁))) (Subtype.ext ?_)).mp h
        exact Prod.ext rfl (eq_ι₀_snd z ht).symm
      · have h := hg₁.component z
        rw [← one_endsDesc h₀ h₁, lift_whiskerRight_assoc, const_comp] at h
        refine (congrArg (fun x ↦ IsCoCartesianEdge q (SSet.yonedaEquiv
          (lift (SSet.const x) (𝟙 Δ[1]) ≫ endsDesc h₀ h₁))) (Subtype.ext ?_)).mp h
        exact Prod.ext rfl (eq_ι₁_snd z ht).symm
    · have h := hf.component ((⟨z, hz⟩, t) : ((A : SSet.{u}) ⊗ Δ[1]).obj _)
      rw [← side_endsDesc h₀ h₁, lift_whiskerRight_assoc] at h
      exact h

/-- **Squares of homotopies with a common end.** Two vertical homotopies with the same end and a
square between their restrictions to a simplicial subset, constant at that end, extend to a
square, whose other side is a vertical homotopy between the beginnings. -/
theorem exists_square (hq : IsCoCartesianFibration q) (A : Z.Subcomplex) {b : Z ⟶ T}
    {H₀ H₁ : Z ⊗ Δ[1] ⟶ Y} (h₀ : IsVerticalHomotopy q b H₀) (h₁ : IsVerticalHomotopy q b H₁)
    (he : ι₁ ≫ H₀ = ι₁ ≫ H₁) (R : ((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y)
    (hR : IsVerticalHomotopy q (fst _ _ ≫ A.ι ≫ b) R)
    (hR₀ : (ι₀ : (A : SSet.{u}) ⟶ _) ▷ Δ[1] ≫ R = A.ι ▷ Δ[1] ≫ H₀)
    (hR₁ : (ι₁ : (A : SSet.{u}) ⟶ _) ▷ Δ[1] ≫ R = A.ι ▷ Δ[1] ≫ H₁)
    (hR₂ : ι₁ ≫ R = fst _ _ ≫ A.ι ≫ ι₁ ≫ H₀) :
    ∃ G : (Z ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y, IsVerticalHomotopy q (fst _ _ ≫ b) G ∧
      (A.ι ▷ Δ[1]) ▷ Δ[1] ≫ G = R ∧ (ι₀ : Z ⟶ _) ▷ Δ[1] ≫ G = H₀ ∧
      (ι₁ : Z ⟶ _) ▷ Δ[1] ≫ G = H₁ ∧ ι₁ ≫ G = fst _ _ ≫ ι₁ ≫ H₀ ∧
      IsVerticalHomotopy q b (ι₀ ≫ G) := by
  have hb : (fst Z Δ[1] ≫ ι₁ ≫ H₀) ≫ q = fst Z Δ[1] ≫ b := by rw [Category.assoc, h₀.ι₁_comp]
  have hv := isVerticalHomotopy_endsDesc (b := fst Z Δ[1] ≫ b) hR₀ hR₁
    (by rw [whiskerRight_fst_assoc]; exact hR) (by rw [ι₀_fst_assoc]; exact h₀)
    (by rw [ι₁_fst_assoc]; exact h₁)
  have hend : ι₁ ≫ endsDesc hR₀ hR₁ =
      (A.unionProd ∂Δ[1]).ι ≫ fst Z Δ[1] ≫ ι₁ ≫ H₀ := by
    ext d ⟨⟨z, t⟩, hx⟩
    change endsValue R H₀ H₁ z t ((ι₁ : (A.unionProd ∂Δ[1] : SSet.{u}) ⟶ _).app d ⟨⟨z, t⟩, hx⟩).2 =
      (ι₁ ≫ H₀).app d z
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with ht | hz
    · rcases subsetCube.mem_boundary_one_iff.1 ht with ht | ht
      · rw [endsValue_zero hR₀ z ht]
        rfl
      · rw [endsValue_one hR₁ z ht, he]
        rfl
    · rw [endsValue_of_mem hz]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hR₂ d)
        ((⟨z, hz⟩, t) : ((A : SSet.{u}) ⊗ Δ[1]).obj d)
  obtain ⟨G, hG, hGi, hG₁⟩ := IsVerticalHomotopy.extend_one hq (A.unionProd ∂Δ[1]).ι
    (fst Z Δ[1] ≫ ι₁ ≫ H₀) (endsDesc hR₀ hR₁) (by rwa [hb]) hend
  rw [hb] at hG
  have hside : (A.ι ▷ Δ[1]) ▷ Δ[1] ≫ G = R := by
    rw [← Subcomplex.unionProd.ι₂_ι A ∂Δ[1], comp_whiskerRight_assoc, hGi, side_endsDesc]
  have h0 : (ι₀ : Z ⟶ _) ▷ Δ[1] ≫ G = H₀ := by
    rw [← Subcomplex.lift_ι (ι₀ : Z ⟶ _) (range_ι₀_le_unionProd A), comp_whiskerRight_assoc, hGi,
      zero_endsDesc]
  have h1 : (ι₁ : Z ⟶ _) ▷ Δ[1] ≫ G = H₁ := by
    rw [← Subcomplex.lift_ι (ι₁ : Z ⟶ _) (range_ι₁_le_unionProd A), comp_whiskerRight_assoc, hGi,
      one_endsDesc]
  refine ⟨G, hG, hside, h0, h1, hG₁, ⟨by rw [hG.ι₀_comp], fun z ↦ ?_⟩⟩
  have key := (isCoCartesianEdge_iff_of_verticalHomotopy hq G _ hG.comp_eq hG.component
    (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1])))).2
  rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp] at key
  refine key ?_
  rw [hG₁, lift_fst_assoc, const_comp]
  refine (congrArg (IsCoCartesianEdge q) ?_).mpr
    (isCoCartesianEdge_degenerateEdge hq ((ι₁ ≫ H₀).app _ z))
  change Y.map _ _ = Y.map _ _
  rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 from Subsingleton.elim _ _]

end InfinityCat.Straightening
