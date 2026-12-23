/-
Free pages on a surface with two families of circles.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.FreeOff
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Transfer

/-!
# Free pages on a surface

A page on a surface with two families of circles is free when there is room for the circles off it,
as for the pages of diagrams.  A free page stays free when the circles are moved off its closure.
It is a page of each diagram with these circles whose surface is the given one with another complex
structure.

## Main definitions

* `FurtherProofs.ContactClass.IsFreePage a b z J Q G`: a free page on a surface.

## Main results

* `FurtherProofs.ContactClass.IsFreePage.moved`: the circles are moved off the page.
* `FurtherProofs.ContactClass.IsFreePage.hasFreePage`: the page of a diagram.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.Contact HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- A page is carried along by an orientation preserving diffeomorphism. -/
theorem IsPage.image {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] {a b : Fin d → Set S}
    {z : S} {J : Set (Fin d)} {Q : Set S} {G : Fin d → ℂ → S} (h : IsPage a b z J Q G)
    (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') (he : IsOrientationPreservingOn e univ) :
    IsPage (fun i => e '' a i) (fun i => e '' b i) (e z) J (e '' Q) fun i => e ∘ G i := by
  have hi : Injective e := e.injective
  exact
  { isOpen := e.toHomeomorph.isOpenMap _ h.isOpen
    continuousOn := fun i hJ => e.continuous.comp_continuousOn (h.continuousOn i hJ)
    injOn := fun i hJ => hi.comp_injOn (h.injOn i hJ)
    disjoint := fun i hJ k hk hik => by
      simp only [onFun, image_comp]
      exact (disjoint_image_iff hi).2 (h.disjoint hJ hk hik)
    mem_iff := fun i hJ w hw => hi.mem_set_image.trans (h.mem_iff i hJ w hw)
    hasLocalDegree := fun i hJ => by
      refine hasLocalDegree_comp (h.hasLocalDegree i hJ) ?_
        (e.contMDiff.mdifferentiable (by simp) _)
        (Eventually.of_forall fun x => e.continuous.continuousAt) (he _ (mem_univ _))
      filter_upwards [isOpen_openStrip.mem_nhds (show (1 / 2 : ℂ) ∈ openStrip by
        norm_num [openStrip])] with w hw
      exact ((h.continuousOn i hJ).mono openStrip_subset_closedStrip).continuousAt
        (isOpen_openStrip.mem_nhds hw)
    isPreconnected := by
      simp only [image_comp, ← image_iUnion₂]
      rw [← image_sdiff hi]
      exact h.isPreconnected.image e e.continuous.continuousOn
    lower := fun i hJ => by
      rw [image_comp, ← image_inter hi, ← image_inter hi, h.lower i hJ]
    upper := fun i hJ => by
      rw [image_comp, ← image_inter hi, ← image_inter hi, h.upper i hJ]
    other := fun i hJ => by
      rw [← image_union]
      exact (disjoint_image_iff hi).2 (h.other i hJ)
    basepoint_mem := mem_image_of_mem e h.basepoint_mem
    basepoint_notMem := fun i hJ => by
      rw [image_comp, hi.mem_set_image]
      exact h.basepoint_notMem i hJ }

/-- The page `Q` of the surface with the circles `a` and `b` is *free*: the rest of the surface is
not disconnected by the circles of one family, which leave the page and come to its edge from inside
only, and the point `z` reaches the edge of the page off the circles. -/
structure IsFreePage (a b : Fin d → Circle → S) (z : S) (J : Set (Fin d)) (Q : Set S)
    (G : Fin d → ℂ → S) : Prop extends
    IsPage (fun i => range (a i)) (fun i => range (b i)) z J Q G where
  lower_inter : ∀ i, range (a i) ∩ closure Q ⊆ closure (range (a i) ∩ Q)
  upper_inter : ∀ i, range (b i) ∩ closure Q ⊆ closure (range (b i) ∩ Q)
  isPreconnected_lower : IsPreconnected (closure Q ∪ ⋃ i, range (a i))ᶜ
  isPreconnected_upper : IsPreconnected (closure Q ∪ ⋃ i, range (b i))ᶜ
  lower_notSubset : ∀ i, ¬range (a i) ⊆ closure Q
  upper_notSubset : ∀ i, ¬range (b i) ⊆ closure Q
  exists_joinedIn : ∃ p ∈ closure (closure Q)ᶜ,
    JoinedIn (closure Q \ ((⋃ i, range (a i)) ∪ ⋃ i, range (b i))) z p

namespace IsFreePage

variable {a b : Fin d → Circle → S} {z : S} {J : Set (Fin d)} {Q : Set S} {G : Fin d → ℂ → S}

/-- **Circles moved off the page** leave it free. -/
theorem moved (h : IsFreePage a b z J Q G) (φ : S ≃ₜ S) (hφ : ∀ x ∈ closure Q, φ x = x) :
    IsFreePage a (fun i => φ ∘ b i) z J Q G := by
  have hc : ∀ i, range (φ ∘ b i) ∩ closure Q = range (b i) ∩ closure Q := fun i =>
    range_comp_inter_eq (e := id) (φ := φ.toEquiv) hφ (b i)
  have hb : ∀ i, range (φ ∘ b i) ∩ Q = range (b i) ∩ Q := fun i => by
    rw [← inter_eq_self_of_subset_right (subset_closure (s := Q)), ← inter_assoc, hc, inter_assoc]
  have hQ : φ '' closure Q = closure Q := (image_congr hφ).trans (image_id' _)
  obtain ⟨p, hp, hpz⟩ := h.exists_joinedIn
  exact
  { h with
    upper := fun i hi => (hb i).trans (h.upper i hi)
    other := fun i hi => by
      obtain ⟨h1, h2⟩ := disjoint_union_left.1 (h.other i hi)
      exact disjoint_union_left.2 ⟨h1, disjoint_iff_inter_eq_empty.2 ((hb i).trans h2.inter_eq)⟩
    upper_inter := fun i => by
      rw [hc, hb]
      exact h.upper_inter i
    isPreconnected_upper := by
      rw [← hQ]
      simp only [range_comp, ← image_iUnion, ← image_union]
      rw [← image_compl_eq φ.bijective]
      exact h.isPreconnected_upper.image _ φ.continuous.continuousOn
    upper_notSubset := fun i hi => h.upper_notSubset i (by
      rintro _ ⟨t, rfl⟩
      have ht : φ (b i t) ∈ closure Q := hi ⟨t, rfl⟩
      rwa [φ.injective (hφ _ ht)] at ht)
    exists_joinedIn := ⟨p, hp, hpz.mono fun x hx => ⟨hx.1, fun hx' => hx.2 (hx'.imp id fun hx' => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
      exact mem_iUnion.2 ⟨i, ((hc i).le ⟨hi, hx.1⟩).1⟩)⟩⟩ }

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {κ : Type*}

/-- **The page of a diagram.**  A free page of a surface is one of each diagram on the surface with
the same circles, whatever its complex structure. -/
theorem hasFreePage {j : κ → Fin d} (h : IsFreePage a b z (range j) Q G) (hj : Injective j)
    (ha : Pairwise fun i k => Disjoint (range (a i)) (range (a k)))
    {D : AnalyticDiagram o} {ι : S → M} (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface)
    (he : IsOrientationPreservingOn e univ) (heι : ∀ x, D.inclusion (e x) = ι x)
    (hz : D.basepoint = e z)
    (hlow : (range fun i => range (D.inclusion ∘ D.lower i)) = range fun i => range (ι ∘ a i))
    (hupp : (range fun i => range (D.inclusion ∘ D.upper i)) = range fun i => range (ι ∘ b i)) :
    HasFreePage D (ι '' Q) fun k => ι ∘ G (j k) := by
  have hD := D.isDiagram.complexStructure.isEmbedding
  obtain rfl : ι = D.inclusion ∘ e := funext fun x => (heι x).symm
  have hι : IsEmbedding (D.inclusion ∘ e) := hD.comp e.toHomeomorph.isEmbedding
  have hinj : ∀ {n : ℕ} {c : Fin n → Circle → M},
      (Pairwise fun i k => Disjoint (range (c i)) (range (c k))) → Injective fun i => range (c i) :=
    fun hc i k hik => by_contra fun hne => disjoint_left.1 (hc hne) (mem_range_self 1)
      (hik.le (mem_range_self 1))
  obtain rfl : d = D.genus + 1 - 1 := by
    have h1 := Nat.card_range_of_injective (hinj D.isDiagram.isPointed.lower_disjoint)
    have h2 := Nat.card_range_of_injective (hinj (c := fun i => (D.inclusion ∘ e) ∘ a i)
      fun i k hik => by
        simp only [range_comp _ (a _)]
        exact (disjoint_image_iff hι.injective).2 (ha hik))
    rw [Nat.card_fin] at h1 h2
    rw [← h1, ← h2, hlow]
  have hQ : D.inclusion ⁻¹' ((D.inclusion ∘ e) '' Q) = e '' Q := by
    rw [image_comp, preimage_image_eq _ hD.injective]
  have hrange : ∀ {c : Fin (D.genus + 1 - 1) → Circle → D.Surface}
      {a : Fin (D.genus + 1 - 1) → Circle → S}, (range fun i => range (D.inclusion ∘ c i)) =
        (range fun i => range ((D.inclusion ∘ e) ∘ a i)) →
      (range fun i => e '' range (a i)) = range (range ∘ c) := fun {c a} hc => by
    refine (image_injective.2 (image_injective.2 hD.injective)) ?_
    rw [← range_comp, ← range_comp]
    refine (congrArg range (funext fun i => ?_)).trans
      (hc.symm.trans (congrArg range (funext fun i => range_comp _ _)))
    rw [comp_apply, ← range_comp, ← range_comp, comp_assoc]
  have hclo : closure (e '' Q) = e '' closure Q := (e.toHomeomorph.image_closure Q).symm
  have hinter : ∀ {c : Fin (D.genus + 1 - 1) → Circle → D.Surface}
      {a : Fin (D.genus + 1 - 1) → Circle → S},
      (range fun i => e '' range (a i)) = range (range ∘ c) →
      (∀ i, range (a i) ∩ closure Q ⊆ closure (range (a i) ∩ Q)) →
      ∀ i, range (c i) ∩ closure (e '' Q) ⊆ closure (range (c i) ∩ e '' Q) := by
    intro c a hc h1 i
    obtain ⟨k, hk⟩ := hc.ge (mem_range_self i)
    replace hk : e '' range (a k) = range (c i) := hk
    have hi : Injective e := e.injective
    rw [← hk, hclo, ← image_inter hi, ← image_inter hi]
    exact (image_mono (h1 k)).trans (image_closure_subset_closure_image e.continuous)
  rw [hasFreePage_iff]
  constructor
  · refine ⟨?_, ⟨fun i => e '' range (a i), fun i => e '' range (b i), j, fun i => e ∘ G i,
      hrange hlow, hrange hupp, hj, fun k w hw => rfl, ?_⟩, ?_, ?_⟩
    · exact (image_subset_range _ _).trans (range_comp_subset_range _ _)
    · rw [hQ, hz]
      exact h.toIsPage.image e he
    · rw [hQ]
      exact hinter (hrange hlow) h.lower_inter
    · rw [hQ]
      exact hinter (hrange hupp) h.upper_inter
  · have hr : range D.inclusion = range (D.inclusion ∘ e) := (e.surjective.range_comp _).symm
    rw [hlow, hupp, hr, hz]
    refine (isFreeOff_range_iff hι).2 ?_
    rw [← hι.isInducing.closure_eq_preimage_closure_image]
    exact ⟨h.isPreconnected_lower, h.isPreconnected_upper, h.lower_notSubset, h.upper_notSubset,
      h.exists_joinedIn⟩

end IsFreePage

end FurtherProofs.ContactClass
