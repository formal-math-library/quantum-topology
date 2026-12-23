/-
Handles put into a manifold in place of a closed set.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Handles put in place of a closed set

Let `K` be a closed subset of a manifold `W`.  A manifold `M` is obtained from `W` by putting
two-handles in place of `K` when it is the union of the open subset `W \ K` and of open subsets
`ℂ × [0, 1]`, one for each index, of which only the axes `0 × [0, 1]` lie outside `W \ K`.

A diffeomorphism of the complements of the closed sets that respects the handles near their axes
extends to the manifolds with the handles, and handles can be put in one after the other.

## Main definitions

* `FurtherNotions.IsHandleAttachment K q j h`.

## Main results

* `FurtherNotions.IsHandleAttachment.exists_diffeomorph`: the extension of diffeomorphisms.
* `FurtherNotions.IsHandleAttachment.exists_stage`: all handles but one first, then the last one.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherNotions

/-- The model of the product of a surface and an interval. -/
abbrev productModel : ModelWithCorners ℝ (ℂ × EuclideanSpace ℝ (Fin 1))
    (ModelProd ℂ (EuclideanHalfSpace 1)) :=
  𝓘(ℝ, ℂ).prod (𝓡∂ 1)

variable {W W' M M' : Type*} [TopologicalSpace W] [TopologicalSpace W'] [TopologicalSpace M]
  [TopologicalSpace M'] [ChartedSpace (ModelProd ℂ (EuclideanHalfSpace 1)) W]
  [ChartedSpace (ModelProd ℂ (EuclideanHalfSpace 1)) W']
  [ChartedSpace (ModelProd ℂ (EuclideanHalfSpace 1)) M]
  [ChartedSpace (ModelProd ℂ (EuclideanHalfSpace 1)) M'] {ι ι' κ : Type*}

/-- `M` is `W` with handles in place of the closed set `K`: the map `j` is an open embedding of
`W \ K`, the maps `h i` are open embeddings of handles, which off their axes are given by `q i`
as parts of `W \ K`, and the axes are disjoint and fill the complement of the image of `j`. -/
structure IsHandleAttachment (K : Set W) (q : ι → ℂ × I → W) (j : W → M) (h : ι → ℂ × I → M) :
    Prop where
  /-- The set taken out is closed. -/
  isClosed : IsClosed K
  /-- The rest is mapped by a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ x ∉ K, IsLocalDiffeomorphAt productModel productModel ∞ j x
  /-- The rest is mapped injectively. -/
  injOn : InjOn j Kᶜ
  /-- The handles are mapped by local diffeomorphisms. -/
  isLocalDiffeomorph : ∀ i, IsLocalDiffeomorph productModel productModel ∞ (h i)
  /-- Off its axis a handle consists of old points. -/
  notMem : ∀ i p, p.1 ≠ 0 → q i p ∉ K
  /-- Off its axis a handle is given by the attaching map. -/
  apply_eq : ∀ i p, p.1 ≠ 0 → h i p = j (q i p)
  /-- The axes are new. -/
  apply_ne : ∀ i s, ∀ x ∉ K, j x ≠ h i (0, s)
  /-- The axes are disjoint intervals. -/
  injective : ∀ i k s t, h i (0, s) = h k (0, t) → i = k ∧ s = t
  /-- There are no other points. -/
  cover : ∀ m, (∃ x ∉ K, j x = m) ∨ ∃ i s, h i (0, s) = m

namespace IsHandleAttachment

variable {K : Set W} {q : ι → ℂ × I → W} {j : W → M} {h : ι → ℂ × I → M}

/-- A map out of the manifold with the handles, given off the closed set and on the axes. -/
theorem exists_desc (A : IsHandleAttachment K q j h) {Z : Type*} (f : W → Z) (g : ι → I → Z) :
    ∃ F : M → Z, (∀ x ∉ K, F (j x) = f x) ∧ ∀ i s, F (h i (0, s)) = g i s := by
  classical
  have hex : ∀ m, ∃ z : Z, (∀ x ∉ K, j x = m → z = f x) ∧ ∀ i s, h i (0, s) = m → z = g i s := by
    intro m
    rcases A.cover m with ⟨x, hx, rfl⟩ | ⟨i, s, rfl⟩
    · exact ⟨f x, fun y hy e => congrArg f (A.injOn hy hx e).symm,
        fun i s e => absurd e.symm (A.apply_ne i s x hx)⟩
    · exact ⟨g i s, fun y hy e => absurd e (A.apply_ne i s y hy), fun k t e => by
        obtain ⟨rfl, rfl⟩ := A.injective k i t s e
        rfl⟩
  choose F hF hF' using hex
  exact ⟨F, fun x hx => hF _ x hx rfl, fun i s => hF' _ i s rfl⟩

/-- A map out of the manifold with the handles is a local diffeomorphism at old points where its
restriction is. -/
theorem isLocalDiffeomorphAt_of_comp (A : IsHandleAttachment K q j h) {Z : Type*}
    [TopologicalSpace Z] [ChartedSpace (ModelProd ℂ (EuclideanHalfSpace 1)) Z] {F : M → Z}
    {f : W → Z} (hF : ∀ x ∉ K, F (j x) = f x) {x : W} (hx : x ∉ K)
    (hf : IsLocalDiffeomorphAt productModel productModel ∞ f x) :
    IsLocalDiffeomorphAt productModel productModel ∞ F (j x) :=
  Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (A.isLocalDiffeomorphAt x hx) hf
    (eventually_of_mem (A.isClosed.isOpen_compl.mem_nhds hx) hF)

/-- **Diffeomorphisms extend over the handles** when near the axes they are automorphisms of the
handles. -/
theorem exists_diffeomorph (A : IsHandleAttachment K q j h) {K' : Set W'} {q' : ι' → ℂ × I → W'}
    {j' : W' → M'} {h' : ι' → ℂ × I → M'} (A' : IsHandleAttachment K' q' j' h') {G : W → W'}
    (hG : ∀ x ∉ K, IsLocalDiffeomorphAt productModel productModel ∞ G x) (hGi : InjOn G Kᶜ)
    (hGK : G '' Kᶜ = K'ᶜ) (e : ι ≃ ι') (k : ι → (ℂ × I) ≃ₘ⟮productModel, productModel⟯ (ℂ × I))
    (hk0 : ∀ i p, (k i p).1 = 0 ↔ p.1 = 0)
    (hk : ∀ i s, ∀ᶠ p in 𝓝 ((0 : ℂ), (s : I)), p.1 ≠ 0 → G (q i p) = q' (e i) (k i p)) :
    ∃ F : M ≃ₘ⟮productModel, productModel⟯ M', ∀ x ∉ K, F (j x) = j' (G x) := by
  have hGK' : ∀ x ∉ K, G x ∉ K' := fun x hx => by
    have := mem_image_of_mem G (show x ∈ Kᶜ from hx)
    rw [hGK] at this
    exact this
  have hk0' : ∀ i s, k i (0, s) = (0, (k i (0, s)).2) := fun i s =>
    Prod.ext ((hk0 i (0, s)).2 rfl) rfl
  obtain ⟨F, hF, hFh⟩ := A.exists_desc (fun x => j' (G x)) fun i s => h' (e i) (k i (0, s))
  have hloc : IsLocalDiffeomorph productModel productModel ∞ F := fun m => by
    rcases A.cover m with ⟨x, hx, rfl⟩ | ⟨i, s, rfl⟩
    · exact A.isLocalDiffeomorphAt_of_comp hF hx
        ((hG x hx).comp productModel M' (A'.isLocalDiffeomorphAt _ (hGK' x hx)))
    · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (A.isLocalDiffeomorph i _)
        (((k i).isLocalDiffeomorph _).comp productModel M' (A'.isLocalDiffeomorph (e i) _)) ?_
      filter_upwards [hk i s] with p hp
      by_cases h0 : p.1 = 0
      · obtain ⟨w, t⟩ := p
        obtain rfl : w = 0 := h0
        exact hFh i t
      · have h1 : (k i p).1 ≠ 0 := fun h => h0 ((hk0 i p).1 h)
        rw [A.apply_eq i p h0, hF _ (A.notMem i p h0), hp h0]
        exact (A'.apply_eq (e i) _ h1).symm
  have hbij : Bijective F := by
    refine ⟨fun m n hmn => ?_, fun m => ?_⟩
    · rcases A.cover m with ⟨x, hx, rfl⟩ | ⟨i, s, rfl⟩ <;>
        rcases A.cover n with ⟨y, hy, rfl⟩ | ⟨l, t, rfl⟩
      · rw [hF x hx, hF y hy] at hmn
        rw [hGi hx hy (A'.injOn (hGK' x hx) (hGK' y hy) hmn)]
      · rw [hF x hx, hFh, hk0'] at hmn
        exact absurd hmn (A'.apply_ne _ _ _ (hGK' x hx))
      · rw [hF y hy, hFh, hk0'] at hmn
        exact absurd hmn.symm (A'.apply_ne _ _ _ (hGK' y hy))
      · rw [hFh, hFh, hk0', hk0' l] at hmn
        obtain ⟨h1, h2⟩ := A'.injective _ _ _ _ hmn
        obtain rfl := e.injective h1
        have h3 : k i (0, s) = k i (0, t) := by rw [hk0', hk0' i t, h2]
        rw [(k i).injective h3]
    · rcases A'.cover m with ⟨y, hy, rfl⟩ | ⟨l, t, rfl⟩
      · have hy' : y ∈ K'ᶜ := hy
        rw [← hGK] at hy'
        obtain ⟨x, hx, rfl⟩ := hy'
        exact ⟨j x, hF x hx⟩
      · obtain ⟨i, rfl⟩ := e.surjective l
        obtain ⟨⟨w, s⟩, hp : k i (w, s) = (0, t)⟩ := (k i).surjective (0, t)
        obtain rfl : w = 0 := (hk0 i (w, s)).1 (by rw [hp])
        exact ⟨h i (0, s), by rw [hFh, hp]⟩
  exact ⟨hloc.diffeomorphOfBijective hbij, hF⟩

/-- **Attaching in stages.**  If `M` is `W` with handles in place of `K ∪ L` and `W₁` is `W` with
all of them but one in place of `K`, then `M` is `W₁` with the last handle in place of `L`. -/
theorem exists_stage {L : Set W} (A : IsHandleAttachment (K ∪ L) q j h) (hKL : Disjoint K L)
    {W₁ : Type*} [TopologicalSpace W₁] [ChartedSpace (ModelProd ℂ (EuclideanHalfSpace 1)) W₁]
    {j₁ : W → W₁} {h₁ : κ → ℂ × I → W₁} {f : κ → ι} {b : ι} (hf : Injective f)
    (hfb : ∀ k, f k ≠ b) (hfs : ∀ i, i = b ∨ ∃ k, f k = i)
    (A₁ : IsHandleAttachment K (q ∘ f) j₁ h₁) (hL : IsClosed (j₁ '' L)) :
    ∃ j₂ : W₁ → M, IsHandleAttachment (j₁ '' L) (fun _ : Unit => j₁ ∘ q b) j₂ (fun _ => h b) ∧
      ∀ x ∉ K ∪ L, j₂ (j₁ x) = j x := by
  obtain ⟨j₂, hj, hh⟩ := A₁.exists_desc j fun k s => h (f k) (0, s)
  have hK : ∀ {x}, x ∉ K ∪ L → x ∉ K := fun hx h => hx (Or.inl h)
  have hLK : ∀ {x}, x ∈ L → x ∉ K := fun hx h => disjoint_left.1 hKL h hx
  have hold : ∀ {x}, x ∉ K → j₁ x ∉ j₁ '' L → x ∉ K ∪ L := fun hx h h' =>
    h'.elim hx fun h' => h (mem_image_of_mem _ h')
  have hoff : ∀ {x}, x ∉ K ∪ L → j₁ x ∉ j₁ '' L := by
    rintro x hx ⟨y, hy, e⟩
    exact hx (Or.inr (A₁.injOn (hK hx) (hLK hy) e.symm ▸ hy))
  refine ⟨j₂, ⟨hL, fun m hm => ?_, fun m hm n hn hmn => ?_, fun _ => A.isLocalDiffeomorph b,
    fun _ p hp => hoff (A.notMem b p hp), fun _ p hp => ?_, fun _ s m hm => ?_,
    fun _ _ s t e => ⟨rfl, (A.injective b b s t e).2⟩, fun m => ?_⟩, fun x hx => hj x (hK hx)⟩
  · rcases A₁.cover m with ⟨x, hx, rfl⟩ | ⟨k, s, rfl⟩
    · exact A₁.isLocalDiffeomorphAt_of_comp hj hx (A.isLocalDiffeomorphAt x (hold hx hm))
    · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (A₁.isLocalDiffeomorph k _)
        (A.isLocalDiffeomorph (f k) _) (Eventually.of_forall fun p => ?_)
      by_cases h0 : p.1 = 0
      · obtain ⟨w, t⟩ := p
        obtain rfl : w = 0 := h0
        exact hh k t
      · rw [A₁.apply_eq k p h0, hj _ (A₁.notMem k p h0), A.apply_eq (f k) p h0]
        rfl
  · rcases A₁.cover m with ⟨x, hx, rfl⟩ | ⟨k, s, rfl⟩ <;>
      rcases A₁.cover n with ⟨y, hy, rfl⟩ | ⟨l, t, rfl⟩
    · rw [hj x hx, hj y hy] at hmn
      rw [A.injOn (hold hx hm) (hold hy hn) hmn]
    · rw [hj x hx, hh] at hmn
      exact absurd hmn (A.apply_ne _ _ _ (hold hx hm))
    · rw [hj y hy, hh] at hmn
      exact absurd hmn.symm (A.apply_ne _ _ _ (hold hy hn))
    · rw [hh, hh] at hmn
      obtain ⟨h1, rfl⟩ := A.injective _ _ _ _ hmn
      rw [hf h1]
  · rw [A.apply_eq b p hp]
    exact (hj _ (hK (A.notMem b p hp))).symm
  · rcases A₁.cover m with ⟨x, hx, rfl⟩ | ⟨k, t, rfl⟩
    · rw [hj x hx]
      exact A.apply_ne b s x (hold hx hm)
    · rw [hh]
      exact fun e => hfb k (A.injective _ _ _ _ e).1
  · rcases A.cover m with ⟨x, hx, rfl⟩ | ⟨i, s, rfl⟩
    · exact Or.inl ⟨j₁ x, hoff hx, hj x (hK hx)⟩
    · rcases hfs i with rfl | ⟨k, rfl⟩
      · exact Or.inr ⟨(), s, rfl⟩
      · refine Or.inl ⟨h₁ k (0, s), ?_, hh k s⟩
        rintro ⟨x, hx, e⟩
        exact A₁.apply_ne k s x (hLK hx) e

end IsHandleAttachment

end FurtherNotions

end
