import Canon.Lemmas.InfinityCat.Filtered.CompactCriterion
import Canon.Lemmas.InfinityCat.UnderVertex.Spheres

/-!
# Weak equivalence with the part over a filtered diagram, from spheres

Let `π` be a left fibration with differences over its base and `h` a cylinder on a filtered shape
ending at a vertex `y`.  Suppose that every sphere in the fibre over `y` differs by a bounding one
from the end of a prism out of a sphere over the diagram, and that a sphere over the diagram whose
prism over a leg ends at zero bounds after transport along an edge of the shape.  Then the
pullback of `π` to the diagram is the pullback to the cylinder up to weak equivalence.

A problem on a boundary is reduced by a difference to one that is zero away from the first face;
the first hypothesis removes its end and the second its start.

## Main results

* `InfinityCat.fills_of_spheres`, `InfinityCat.isWeakEquivalence_start_of_spheres`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits SSet Opposite
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace InfinityCat

variable {U X K : SSet.{u}} {π : U ⟶ X} (G : SubtractionOver π) {h : K ⊗ Δ[1] ⟶ X} {y : X _⦋0⦌}
  (hπ : leftFibrations π) (hy : ι₁ ≫ h = const y)

variable (h y) in
/-- Every sphere at the apex differs by a bounding one from the end of a prism from a sphere over
the diagram. -/
def SpheresSurjective : Prop :=
  ∀ (d : ℕ) (t : Δ[d] ⟶ U), IsSphere G y t →
    ∃ (k : K _⦋0⦌) (x : Δ[d] ⟶ U), IsSphere G (legStart h k) x ∧
      ∀ Φ : Δ[d] ⊗ Δ[1] ⟶ U, IsPrism G (legEdge h k) Φ → ι₀ ≫ Φ = x →
        ∀ e : t ≫ π = (ι₁ ≫ Φ) ≫ π, IsNull G y (G.subHom t (ι₁ ≫ Φ) e)

variable (h y) in
/-- A sphere over the diagram whose prism over a leg ends at zero bounds after transport. -/
def SpheresInjective : Prop :=
  ∀ (d : ℕ) (k : K _⦋0⦌) (x : Δ[d] ⟶ U), IsSphere G (legStart h k) x →
    ∀ Φ : Δ[d] ⊗ Δ[1] ⟶ U, IsPrism G (legEdge h k) Φ → ι₀ ≫ Φ = x → ι₁ ≫ Φ = zeroOn G y →
      ∃ (k' : K _⦋0⦌) (e : SSet.Edge k k'),
        ∀ P : Δ[d] ⊗ Δ[1] ⟶ U, IsPrism G (e.toMap ≫ ι₀ ≫ h) P → ι₀ ≫ P = x →
          IsNull G (legStart h k') (ι₁ ≫ P)

/-- A family of paths that is zero away from the first face and at its end. -/
structure IsBasedFamily (hy : ι₁ ≫ h = const y) {m : ℕ} (k : K _⦋0⦌)
    (Φ : (∂Δ[m + 1] : SSet.{u}) ⊗ Δ[1] ⟶ U) : Prop where
  isPath : IsPath π h (const k) Φ
  face : ∀ l : Fin (m + 1), boundary.ι l.succ ▷ Δ[1] ≫ Φ = zeroPath G h (const k)
  end_eq : ι₁ ≫ Φ = zeroOn G y

variable {G} {m : ℕ} {k k' : K _⦋0⦌} {Φ : (∂Δ[m + 1] : SSet.{u}) ⊗ Δ[1] ⟶ U}

include hπ in
/-- A based family is transported along an edge to a based family, with zero sides and end. -/
theorem IsBasedFamily.exists_transport (hΦ : IsBasedFamily G hy k Φ) (e : SSet.Edge k k') :
    ∃ H : ((∂Δ[m + 1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ U,
      IsPath π h (snd _ _ ≫ e.toMap) H ∧ (ι₀ ▷ Δ[1] ≫ H = Φ) ∧ ι₁ ≫ H = zeroOn G y ∧
        (∀ l : Fin (m + 1), (boundary.ι l.succ ▷ Δ[1]) ▷ Δ[1] ≫ H =
          zeroPath G h (snd _ _ ≫ e.toMap)) ∧
        IsBasedFamily G hy k' (ι₁ ▷ Δ[1] ≫ H) := by
  obtain ⟨H, hH, hHj, hH₀, hH₁⟩ := exists_path_homotopy hy hπ
    (horn.toBoundary (0 : Fin (m + 2))) (snd _ _ ≫ e.toMap) (zeroOn G y) (G.zero_over _)
    (zeroPath G h (snd _ _ ≫ e.toMap)) Φ
    (by rw [whiskerRight_snd_assoc]; exact isPath_zero π h G _)
    (by rw [ι₁_zeroPath G hy, ← Category.assoc, comp_const])
    (by rw [Edge.ι₀_snd_toMap]; exact hΦ.isPath)
    (by rw [hΦ.end_eq, ← Category.assoc, comp_const])
    (horn.tensor_hom_ext fun l hl ↦ by
      obtain ⟨l, rfl⟩ := Fin.eq_succ_of_ne_zero hl
      rw [← comp_whiskerRight_assoc, horn.ι_toBoundary, hΦ.face, comp_zeroPath,
        Edge.ι₀_snd_toMap, comp_zeroPath, comp_const])
  have hface : ∀ l : Fin (m + 1), (boundary.ι l.succ ▷ Δ[1]) ▷ Δ[1] ≫ H =
      zeroPath G h (snd _ _ ≫ e.toMap) := fun l ↦ by
    rw [← horn.ι_toBoundary (0 : Fin (m + 2)) l.succ (Fin.succ_ne_zero l), comp_whiskerRight,
      comp_whiskerRight_assoc, hHj, comp_zeroPath, whiskerRight_snd_assoc]
  refine ⟨H, hH, hH₀, hH₁, hface, ?_, fun l ↦ ?_, ?_⟩
  · have := hH.restrict (ι₁ : (∂Δ[m + 1] : SSet.{u}) ⟶ _ ⊗ Δ[1])
    rwa [Edge.ι₁_snd_toMap] at this
  · rw [← comp_whiskerRight_assoc, ← ι₁_comp, comp_whiskerRight_assoc, hface, comp_zeroPath,
      Edge.ι₁_snd_toMap]
  · rw [ι₁_comp_assoc, hH₁, ← Category.assoc, comp_const]

include hπ in
/-- A based family with a filler whose end bounds is filled. -/
theorem IsBasedFamily.fills_of_isNull_end {v : K _⦋0⦌}
    {Φ₂ : (∂Δ[m + 1] : SSet.{u}) ⊗ Δ[1] ⟶ U} (hΦ₂ : IsBasedFamily G hy v Φ₂)
    (D : Δ[m + 1] ⊗ Δ[1] ⟶ U) (hD : IsPath π h (const v) D)
    (hDu : ∂Δ[m + 1].ι ▷ Δ[1] ≫ D = Φ₂) {R : Δ[m + 1 + 1] ⟶ U} (hR : R ≫ π = const y)
    (hD₁ : ι₁ ≫ D = stdSimplex.δ 0 ≫ R)
    (hRl : ∀ j : Fin (m + 2), stdSimplex.δ j.succ ≫ R = zeroOn G y) :
    Fills π hy ∂Δ[m + 1].ι (zeroOn G y) v Φ₂ := by
  let F : ∀ l : Fin (m + 3), l ≠ 1 → (Δ[m + 1] ⊗ Δ[1] ⟶ U) := fun l _ ↦
    if l = 0 then D else zeroPath G h (const v)
  obtain ⟨W₀, hW₀⟩ := horn.exists_tensor_desc F fun a b ha hb hab ↦ by
    have hb₀ : b ≠ 0 := Fin.ne_zero_of_lt hab
    simp only [F, if_neg hb₀, comp_zeroPath_const]
    split_ifs with ha₀
    · subst ha₀
      obtain ⟨b, rfl⟩ := b.eq_succ_of_ne_zero hb₀
      have hb' : b ≠ 0 := fun e ↦ hb (by rw [e]; rfl)
      obtain ⟨l, rfl⟩ := b.eq_succ_of_ne_zero hb'
      rw [Fin.pred_succ, ← boundary.ι_ι, comp_whiskerRight_assoc, hDu, hΦ₂.face]
    · rw [comp_zeroPath_const]
  obtain ⟨W, hW, hWu, hW₁⟩ := exists_path_horn hy hπ (n := m + 1) (i := 1)
    (by rw [Fin.lt_def]; simp) (const v) R hR W₀
    (horn.tensor_hom_ext fun l hl ↦ by
      rw [← Category.assoc, hW₀, ← comp_whiskerRight_assoc (horn.ι _ l hl), comp_const, comp_const]
      simp only [F]
      split_ifs
      · exact hD
      · exact isPath_zero π h G _)
    (horn.hom_ext' fun l hl ↦ by
      rw [← ι₁_comp_assoc, hW₀, horn.ι_ι_assoc]
      simp only [F]
      split_ifs with hl₀
      · rw [hD₁, hl₀]
      · obtain ⟨l, rfl⟩ := l.eq_succ_of_ne_zero hl₀
        rw [hRl, ι₁_zeroPath G hy])
  have h1 : (1 : Fin (m + 3)) = (0 : Fin (m + 2)).succ := rfl
  have hfill := Fills.base (hy := hy) (i := ∂Δ[m + 1].ι) (σ := zeroOn G y) (k := v)
    (stdSimplex.δ (1 : Fin (m + 3)) ▷ Δ[1] ≫ W)
    (by simpa using hW.restrict (stdSimplex.δ (1 : Fin (m + 3))))
    (by rw [ι₁_comp_assoc, hW₁, h1, hRl])
  suffices e₂ : ∂Δ[m + 1].ι ▷ Δ[1] ≫ stdSimplex.δ (1 : Fin (m + 3)) ▷ Δ[1] ≫ W =
      Φ₂ by rwa [e₂] at hfill
  refine boundary.tensor_hom_ext fun l ↦ ?_
  induction l using Fin.cases with
  | zero =>
    have hd : stdSimplex.δ.{u} (0 : Fin (m + 2)) ≫ stdSimplex.δ (1 : Fin (m + 3)) =
        stdSimplex.δ 0 ≫ horn.ι 1 0 (by simp) ≫ Λ[m + 2, 1].ι := by
      rw [horn.ι_ι]
      simpa only [Fin.succ_zero_eq_one, Fin.castSucc_zero] using
        stdSimplex.δ_comp_δ.{u} (le_refl (0 : Fin (m + 2)))
    rw [← comp_whiskerRight_assoc (boundary.ι _), boundary.ι_ι, ← comp_whiskerRight_assoc, hd,
      comp_whiskerRight_assoc, comp_whiskerRight_assoc, hWu, hW₀]
    simp only [F, ↓reduceIte]
    rw [← boundary.ι_ι, comp_whiskerRight_assoc, hDu]
  | succ l =>
    have hl : (1 : Fin (m + 3)) ≠ l.succ.succ := (Fin.succ_injective _).ne (Fin.succ_ne_zero l).symm
    have hd : stdSimplex.δ.{u} l.succ ≫ stdSimplex.δ (1 : Fin (m + 3)) =
        stdSimplex.δ 1 ≫ horn.ι 1 l.succ.succ hl.symm ≫ Λ[m + 2, 1].ι := by
      rw [horn.ι_ι]
      have h₁ : (1 : Fin (m + 2)) ≤ l.succ := by
        rw [← Fin.succ_zero_eq_one]; exact Fin.succ_le_succ_iff.2 (Fin.zero_le l)
      simpa only [Fin.castSucc_one] using (stdSimplex.δ_comp_δ.{u} h₁).symm
    rw [← comp_whiskerRight_assoc (boundary.ι _), boundary.ι_ι, ← comp_whiskerRight_assoc, hd,
      comp_whiskerRight_assoc, comp_whiskerRight_assoc, hWu, hW₀]
    simp only [F, if_neg (Fin.succ_ne_zero l.succ), comp_zeroPath_const, hΦ₂.face]


include hπ in
/-- A based family whose start bounds is filled after transport. -/
theorem IsBasedFamily.fills_of_isNull_start {Φ₁ : (∂Δ[m + 1] : SSet.{u}) ⊗ Δ[1] ⟶ U}
    (hK : ∀ k k' : K _⦋0⦌, ∃ v, Nonempty (SSet.Edge k v) ∧ Nonempty (SSet.Edge k' v))
    (hS : SpheresSurjective G h y) (hΦ₁ : IsBasedFamily G hy k' Φ₁) {R : Δ[m + 1] ⟶ U}
    (hR : R ≫ π = const (legStart h k')) (hstart : ∂Δ[m + 1].ι ≫ R = ι₀ ≫ Φ₁) :
    Fills π hy ∂Δ[m + 1].ι (zeroOn G y) k' Φ₁ := by
  obtain ⟨Ψ, hΨ, hΨu, hΨ₀⟩ := hπ.exists_homotopy_lift ∂Δ[m + 1].ι
    ((const k' : Δ[m + 1] ⟶ K) ▷ Δ[1] ≫ h) Φ₁ R
    (by rw [hΦ₁.isPath, ← comp_whiskerRight_assoc, comp_const])
    (by rw [hR, ι₀_comp_assoc, const_comp]) hstart
  have hτ : IsSphere G y (ι₁ ≫ Ψ) := by
    refine ⟨IsPath.end_comp hy hΨ, ?_⟩
    rw [← ι₁_comp_assoc, hΨu, hΦ₁.end_eq]
  obtain ⟨k'', x, hx'', hxS⟩ := hS (m + 1) _ hτ
  obtain ⟨Φx, hΦx, hΦxu, hΦx₀⟩ := hπ.exists_homotopy_lift ∂Δ[m + 1].ι
    ((const k'' : Δ[m + 1] ⟶ K) ▷ Δ[1] ≫ h) (zeroPath G h (const k'')) x
    (by rw [G.zero_over, ← comp_whiskerRight_assoc, comp_const])
    (by rw [hx''.1, ι₀_comp_assoc, const_comp]) (by rw [hx''.2, ι₀_zeroPath])
  have hΦx' : IsPath π h (const k'') Φx := hΦx
  obtain ⟨Rρ, hRρ, hRρ₀, hRρl⟩ := hxS Φx
    ⟨by rw [hΦx, const_whiskerRight_comp], by rw [hΦxu, zeroPath, const_whiskerRight_comp]⟩ hΦx₀
    (by rw [hΦx'.end_comp hy, hτ.1])
  -- transport both to one vertex
  obtain ⟨v, ⟨e'⟩, ⟨e''⟩⟩ := hK k' k''
  obtain ⟨H', hH', hH'₀, hH'₁, hH'face, hΦ₂⟩ := hΦ₁.exists_transport hπ hy e'
  suffices hs : Fills π hy ∂Δ[m + 1].ι (zeroOn G y) v (ι₁ ▷ Δ[1] ≫ H') by
    rw [← hH'₀]
    exact Fills.step e' H' hH' (by rw [hH'₁]; simp only [zeroOn, ← Category.assoc, comp_const]) hs
  obtain ⟨T, hT, hTu, hT₀, hT₁⟩ := exists_path_homotopy hy hπ ∂Δ[m + 1].ι
    (snd _ _ ≫ e'.toMap) (fst _ _ ≫ ι₁ ≫ Ψ) (by rw [Category.assoc, hτ.1, comp_const]) H' Ψ
    (by rw [whiskerRight_snd_assoc]; exact hH')
    (by rw [hH'₁, whiskerRight_fst_assoc, hτ.2, ← Category.assoc, comp_const])
    (by rw [Edge.ι₀_snd_toMap]; exact hΨ) (by rw [ι₀_fst_assoc])
    (by rw [hΨu, hH'₀])
  obtain ⟨S, hSP, hSu, hS₀, hS₁⟩ := exists_path_homotopy hy hπ ∂Δ[m + 1].ι
    (snd _ _ ≫ e''.toMap) (fst _ _ ≫ ι₁ ≫ Φx)
    (by rw [Category.assoc, hΦx'.end_comp hy, comp_const])
    (zeroPath G h (snd _ _ ≫ e''.toMap)) Φx
    (by rw [whiskerRight_snd_assoc]; exact isPath_zero π h G _)
    (by rw [ι₁_zeroPath G hy, whiskerRight_fst_assoc, ← ι₁_comp_assoc, hΦxu, ι₁_zeroPath G hy,
      ← Category.assoc, comp_const])
    (by rw [Edge.ι₀_snd_toMap]; exact hΦx') (by rw [ι₀_fst_assoc])
    (by rw [hΦxu, comp_zeroPath, Edge.ι₀_snd_toMap])
  have hTv : IsPath π h (const v) (ι₁ ▷ Δ[1] ≫ T) := by
    have := hT.restrict (ι₁ : Δ[m + 1] ⟶ _ ⊗ Δ[1]); rwa [Edge.ι₁_snd_toMap] at this
  have hSv : IsPath π h (const v) (ι₁ ▷ Δ[1] ≫ S) := by
    have := hSP.restrict (ι₁ : Δ[m + 1] ⟶ _ ⊗ Δ[1]); rwa [Edge.ι₁_snd_toMap] at this
  let D : Δ[m + 1] ⊗ Δ[1] ⟶ U :=
    G.subHom (ι₁ ▷ Δ[1] ≫ T) (ι₁ ▷ Δ[1] ≫ S) (by rw [hTv, hSv])
  have hD : IsPath π h (const v) D := by rw [IsPath, G.subHom_comp]; exact hTv
  have hDu : ∂Δ[m + 1].ι ▷ Δ[1] ≫ D = ι₁ ▷ Δ[1] ≫ H' := by
    rw [G.comp_subHom, G.subHom_congr
      (show _ = ι₁ ▷ Δ[1] ≫ H' by
        rw [← comp_whiskerRight_assoc, ← ι₁_comp, comp_whiskerRight_assoc, hTu])
      (show _ = zeroPath G h (const v) by
        rw [← comp_whiskerRight_assoc, ← ι₁_comp, comp_whiskerRight_assoc, hSu, comp_zeroPath,
          Edge.ι₁_snd_toMap])]
    exact G.subHom_zero _ _
  have hD₁ : ι₁ ≫ D = stdSimplex.δ 0 ≫ Rρ := by
    rw [G.comp_subHom, hRρ₀]
    refine G.subHom_congr ?_ ?_ _
    · rw [ι₁_comp_assoc, hT₁, ι₁_fst_assoc]
    · rw [ι₁_comp_assoc, hS₁, ι₁_fst_assoc]
  exact hΦ₂.fills_of_isNull_end hπ hy D hD hDu hRρ (hD₁.trans (by rfl)) hRρl

include hπ in
/-- A based family is filled after transport. -/
theorem IsBasedFamily.fills
    (hK : ∀ k k' : K _⦋0⦌, ∃ v, Nonempty (SSet.Edge k v) ∧ Nonempty (SSet.Edge k' v))
    (hS : SpheresSurjective G h y) (hI : SpheresInjective G h y)
    (hΦ : IsBasedFamily G hy k Φ) :
    Fills π hy ∂Δ[m + 1].ι (zeroOn G y) k Φ := by
  let j₀ : Δ[m] ⟶ (∂Δ[m + 1] : SSet.{u}) := boundary.ι 0
  -- the first face is a prism from a sphere, ending at zero
  have hz : ∂Δ[m].ι ▷ Δ[1] ≫ j₀ ▷ Δ[1] ≫ Φ = zeroPath G h (const k) :=
    (boundary_face_zero_agree (g := zeroPath G h (const k))
      fun l ↦ by rw [hΦ.face, comp_zeroPath_const]).trans
      (by rw [comp_zeroPath_const, comp_zeroPath_const])
  have hp : IsPrism G (legEdge h k) (j₀ ▷ Δ[1] ≫ Φ) := by
    refine ⟨?_, hz.trans (by rw [zeroPath, const_whiskerRight_comp])⟩
    rw [hΦ.isPath.restrict j₀, comp_const, const_whiskerRight_comp]
  have hx : IsSphere G (legStart h k) (ι₀ ≫ j₀ ▷ Δ[1] ≫ Φ) := by
    refine ⟨?_, ?_⟩
    · rw [(hΦ.isPath.restrict j₀).start_comp, comp_const, const_comp]
    · rw [← ι₀_comp_assoc, hz, ι₀_zeroPath]
  obtain ⟨k', e, he⟩ := hI m k _ hx _ hp rfl
    (by rw [ι₁_comp_assoc, hΦ.end_eq, ← Category.assoc, comp_const])
  obtain ⟨H, hH, hH₀, hH₁, hHface, hΦ₁⟩ := hΦ.exists_transport hπ hy e
  suffices hs : Fills π hy ∂Δ[m + 1].ι (zeroOn G y) k' (ι₁ ▷ Δ[1] ≫ H) by
    rw [← hH₀]
    exact Fills.step e H hH (by rw [hH₁]; simp only [zeroOn, ← Category.assoc, comp_const]) hs
  -- the transported start bounds
  obtain ⟨R, hR, hR₀, hRl⟩ := he (j₀ ▷ Δ[1] ≫ ι₀ ≫ H) ⟨by
      rw [Category.assoc, hH.start_comp]; simp only [Category.assoc, whiskerRight_snd_assoc], by
      rw [boundary_face_zero_agree (g := ι₀ ≫ zeroPath G h (snd _ _ ≫ e.toMap)) fun l ↦ by
        rw [← ι₀_comp_assoc, ← ι₀_comp_assoc, hHface, comp_zeroPath, whiskerRight_snd_assoc]]
      rw [← ι₀_comp_assoc, ← ι₀_comp_assoc, comp_zeroPath, comp_zeroPath]
      simp [zeroPath]⟩
    (by rw [← hH₀, ι₀_comp_assoc, ι₀_comp_assoc, ι₀_comp_assoc])
  generalize hΦ₁def : ι₁ ▷ Δ[1] ≫ H = Φ₁ at hΦ₁ ⊢
  have hstart : ∂Δ[m + 1].ι ≫ R = ι₀ ≫ Φ₁ := by
    refine boundary.hom_ext fun l ↦ ?_
    induction l using Fin.cases with
    | zero =>
      rw [boundary.ι_ι_assoc, hR₀, ← hΦ₁def]
      simp only [ι₁_comp_assoc, ι₀_comp_assoc, j₀]
    | succ l =>
      rw [boundary.ι_ι_assoc, hRl, ← ι₀_comp_assoc, hΦ₁.face, ι₀_zeroPath]
  exact hΦ₁.fills_of_isNull_start hπ hy hK hS hR hstart

include hπ in
/-- Every problem on the boundary of a simplex is filled after transport. -/
theorem fills_of_spheres
    (hK : ∀ k k' : K _⦋0⦌, ∃ v, Nonempty (SSet.Edge k v) ∧ Nonempty (SSet.Edge k' v))
    (hS : SpheresSurjective G h y) (hI : SpheresInjective G h y) {d : ℕ} {σ : Δ[d] ⟶ U}
    (hσ : σ ≫ π = const y) {k : K _⦋0⦌} {Φ : (∂Δ[d] : SSet.{u}) ⊗ Δ[1] ⟶ U}
    (hΦ : IsPath π h (const k) Φ) (hΦσ : ι₁ ≫ Φ = ∂Δ[d].ι ≫ σ) :
    Fills π hy ∂Δ[d].ι σ k Φ := by
  obtain _ | m := d
  · -- a point
    obtain ⟨k'', x, hx, hxS⟩ := hS 0 σ ⟨hσ, boundary.hom_ext₀⟩
    obtain ⟨Φx, hΦx, hΦx₀⟩ : ∃ Φx, IsPath π h (const k'') Φx ∧ ι₀ ≫ Φx = x := by
      obtain ⟨L, hL, -, hL₀⟩ := hπ.exists_homotopy_lift ∂Δ[0].ι
        ((const k'' : Δ[0] ⟶ K) ▷ Δ[1] ≫ h) (zeroPath G h (const k'')) x
        (boundary.tensor_hom_ext₀' _ _) (by rw [hx.1, ι₀_comp_assoc, const_comp])
        boundary.hom_ext₀
      exact ⟨L, hL, hL₀⟩
    obtain ⟨R, hR, hR₀, hRl⟩ := hxS Φx
      ⟨by rw [hΦx, const_whiskerRight_comp], boundary.tensor_hom_ext₀' _ _⟩ hΦx₀
      (by rw [hΦx.end_comp hy, hσ])
    obtain ⟨v, ⟨e⟩, ⟨e''⟩⟩ := hK k k''
    obtain ⟨S, hSP, -, hS₁⟩ := exists_transport_path hy hπ e'' Φx hΦx
    have hSv : IsPath π h (const v) (ι₁ ▷ Δ[1] ≫ S) := by
      have := hSP.restrict (ι₁ : Δ[0] ⟶ _ ⊗ Δ[1]); rwa [Edge.ι₁_snd_toMap] at this
    let τ : Δ[1] ⟶ U := stdSimplex.isTerminalObj₀.from _ ≫ ι₁ ≫ Φx
    have hτ : τ ≫ π = const y := by rw [Category.assoc, hΦx.end_comp hy, comp_const]
    have hτi : ∀ i, stdSimplex.δ (i : Fin 2) ≫ τ = ι₁ ≫ Φx := fun i ↦ by
      rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]
    let R' : Δ[1] ⟶ U := G.subHom R (G.subHom ((τ ≫ π) ≫ G.zero) τ (G.zero_over _))
      (by rw [hR, G.subHom_comp, G.zero_over, hτ])
    have hR' : R' ≫ π = const y := by rw [G.subHom_comp, hR]
    have hR'₀ : stdSimplex.δ (0 : Fin 2) ≫ R' = σ := by
      rw [G.comp_subHom, G.subHom_congr hR₀ (g' := G.subHom
        (((ι₁ ≫ Φx) ≫ π) ≫ G.zero) (ι₁ ≫ Φx) (G.zero_over _)) (by
          rw [G.comp_subHom]
          exact G.subHom_congr (by simp only [← Category.assoc, hτi]) (hτi 0) _)]
      exact G.subHom_cancel _ _ _
    have hR₁ : stdSimplex.δ (1 : Fin 2) ≫ R = zeroOn G y := hRl 0
    have hR'₁ : stdSimplex.δ (1 : Fin 2) ≫ R' = ι₁ ≫ Φx := by
      rw [G.comp_subHom, G.subHom_congr (f' := G.subHom (ι₁ ≫ Φx) (ι₁ ≫ Φx) rfl)
        (hR₁.trans (by rw [G.subHom_self, hΦx.end_comp hy]))
        (g' := G.subHom (((ι₁ ≫ Φx) ≫ π) ≫ G.zero) (ι₁ ≫ Φx) (G.zero_over _)) (by
          rw [G.comp_subHom]
          exact G.subHom_congr (by simp only [← Category.assoc, hτi]) (hτi 1) _)]
      exact G.subHom_cancel _ _ _
    obtain ⟨W, hW, -, hW₁⟩ := exists_path_horn hy hπ (n := 0) (i := 0) (by simp) (const v) R' hR'
      (stdSimplex.isTerminalObj₀.from _ ▷ Δ[1] ≫ ι₁ ▷ Δ[1] ≫ S)
      (by simpa using hSv.restrict (stdSimplex.isTerminalObj₀.from _))
      (horn.hom_ext' fun l hl ↦ by
        obtain rfl : l = 1 := by fin_cases l <;> simp_all
        rw [horn.ι_ι_assoc, hR'₁, ι₁_comp_assoc, ι₁_comp_assoc, hS₁, ι₁_fst_assoc,
          ← Category.assoc (horn.ι _ _ _), stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _),
          Category.id_comp])
    have hfill := Fills.base (hy := hy) (i := ∂Δ[0].ι) (σ := σ) (k := v)
      (stdSimplex.δ (0 : Fin 2) ▷ Δ[1] ≫ W)
      (by simpa using hW.restrict (stdSimplex.δ (0 : Fin 2)))
      (by rw [ι₁_comp_assoc, hW₁, hR'₀])
    have := Fills.step (hy := hy) (i := ∂Δ[0].ι) (σ := σ) e
      (zeroPath G h (snd (∂Δ[0] : SSet.{u}) Δ[1] ≫ e.toMap)) (isPath_zero π h G _)
      (boundary.tensor_hom_ext₀' _ _)
      (by convert hfill using 1; exact boundary.tensor_hom_ext₀' _ _)
    convert this using 1
    exact boundary.tensor_hom_ext₀' _ _
  · -- make the problem zero away from the first face
    obtain ⟨Ψ, hΨ, hΨu, hΨ₁⟩ := exists_path_horn hy hπ (n := m) (i := 0) Fin.last_pos
      (const k) σ hσ (horn.toBoundary 0 ▷ Δ[1] ≫ Φ)
      (by simpa using hΦ.restrict (horn.toBoundary (0 : Fin (m + 2))))
      (by rw [ι₁_comp_assoc, hΦσ, horn.toBoundary_ι_assoc])
    have hov : Φ ≫ π = (∂Δ[m + 1].ι ▷ Δ[1] ≫ Ψ) ≫ π := by
      rw [hΦ, Category.assoc, hΨ, ← comp_whiskerRight_assoc, comp_const]
    let Φ' := G.subHom Φ (∂Δ[m + 1].ι ▷ Δ[1] ≫ Ψ) hov
    have hΦ' : IsBasedFamily G hy k Φ' := by
      refine ⟨by rw [IsPath, G.subHom_comp]; exact hΦ, fun l ↦ ?_, ?_⟩
      · rw [G.comp_subHom, G.subHom_congr rfl (g' := boundary.ι l.succ ▷ Δ[1] ≫ Φ) ?_]
        · rw [G.subHom_self, hΦ.restrict, comp_const]
        · have e := congrArg (horn.ι 0 l.succ (Fin.succ_ne_zero l) ▷ Δ[1] ≫ ·) hΨu
          simp only [← comp_whiskerRight_assoc, horn.ι_toBoundary, horn.ι_ι] at e
          rw [← comp_whiskerRight_assoc, boundary.ι_ι, e]
      · rw [G.comp_subHom, G.subHom_congr rfl (g' := ι₁ ≫ Φ)
          (by rw [ι₁_comp_assoc, hΨ₁, hΦσ]), G.subHom_self, hΦ.end_comp hy]
    let Ψ' : Δ[m + 1] ⊗ Δ[1] ⟶ U :=
      G.subHom ((Ψ ≫ π) ≫ G.zero) Ψ (G.zero_over _)
    obtain ⟨h₁, h₂, hf⟩ := (hΦ'.fills hπ hy hK hS hI).sub G hπ Ψ'
      (by rw [IsPath, G.subHom_comp, G.zero_over]; exact hΨ)
    have hσ0 : zeroOn G y = G.subHom σ σ rfl := by rw [G.subHom_self, hσ]
    convert hf using 1
    · refine ((G.subHom_congr hσ0 ?_ h₁).trans (G.subHom_cancel σ σ rfl)).symm
      rw [G.comp_subHom]
      exact G.subHom_congr (by simp only [← Category.assoc, hΨ₁]) hΨ₁ _
    · refine ((G.subHom_congr rfl ?_ h₂).trans (G.subHom_cancel _ _ hov)).symm
      rw [G.comp_subHom]
      exact G.subHom_congr (by simp only [Category.assoc]) rfl _

include hπ hy in
/-- **Spheres detect the start.**  Over a filtered shape, surjectivity and injectivity on spheres
make the pullback to the diagram weakly equivalent to the pullback to the cylinder. -/
theorem isWeakEquivalence_start_of_spheres
    (hK : ∀ (A : SSet.{u}) [A.Finite] (s : A ⟶ K), ∃ (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
    (hS : SpheresSurjective G h y) (hI : SpheresInjective G h y) :
    HigherCat.IsWeakEquivalence
      (pullback.fst (legPullback π h) (ι₀ : (Δ[0] : SSet.{u}) ⊗ K ⟶ _)) := by
  have hK₂ : ∀ k k' : K _⦋0⦌, ∃ v, Nonempty (SSet.Edge k v) ∧ Nonempty (SSet.Edge k' v) := by
    intro k k'
    obtain ⟨v, H, hH₀, hH₁⟩ := hK _ (Eventual.endsDesc (M := (Δ[0] : SSet.{u}))
      (Z := (Δ[0] : SSet.{u})) (const k) (const k'))
    have key : ∀ ε c, Eventual.endIncl (Δ[0] : SSet.{u}) ε ▷ Δ[0] ≫
        Eventual.endsDesc (const k) (const k') = const c → Nonempty (SSet.Edge c v) := by
      intro ε c hc
      let j := lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 _) ≫ Eventual.endIncl (Δ[0] : SSet.{u}) ε ▷ Δ[0]
      exact ⟨(exists_edge_of_pointHomotopy (j ▷ Δ[1] ≫ H)
        (by rw [ι₀_comp_assoc, hH₀, Category.assoc, hc, comp_const])
        (by rw [ι₁_comp_assoc, hH₁, comp_const])).choose⟩
    exact ⟨v, key 0 k (by simp), key 1 k' (by simp)⟩
  have : KanComplex (Δ[0] : SSet.{u}) :=
    (isFibrant_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2 inferInstance
  have hg : leftFibrations (pullback.snd π (const (X := (Δ[0] : SSet.{u})) y)) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback π _) hπ
  have := hg.fibration_of_kanComplex
  have : KanComplex (endFibre π y) :=
    (isFibrant_iff_of_isTerminal (pullback.snd π (const y)) stdSimplex.isTerminalObj₀).2
      inferInstance
  refine Eventual.isWeakEquivalence_start_of_solvable (leftFibrations_legPullback π h hπ)
    (isPullback_legEndIncl (π := π) hy) hK fun d σ k u hu ↦ ?_
  obtain ⟨he, hs⟩ := ι₁_legPathMap_of_endMap hy hu
  have hΦ : IsPath π h (const k) (legPathMap u) := by
    have := isPath_legPathMap (π := π) u; rwa [IsPath, hs] at this
  have hσ : (σ ≫ pullback.fst _ _) ≫ π = const y := by
    rw [Category.assoc, pullback.condition, comp_const, comp_const]
  obtain ⟨_, _, hsolv⟩ := fills_of_spheres hπ hy hK₂ hS hI hσ hΦ
    (by rw [he, Category.assoc])
  convert hsolv
  · exact endFibre_hom_ext π (pullback.lift_fst _ _ _).symm
  · exact legPath_ext (legPathMap_mkPath hΦ).symm (hs.trans (pathShape_mkPath hΦ).symm)

end InfinityCat
