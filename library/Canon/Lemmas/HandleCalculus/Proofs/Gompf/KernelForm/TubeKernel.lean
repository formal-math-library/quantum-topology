/-
The kernel of a map over an open set comes from the tubes about the complement.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Umkehr

/-!
# The kernel of a map over an open set

Let `f : X → Y` be an isomorphism on homology with coefficients in a system of rank one on `Y`, and
`W` an open set of `Y`.  Let `V` be open such that `f` is a homeomorphism over a neighbourhood of
the complement of `W ∪ V`, and let `t` parametrise the tubes: an open part of the preimage of `V`
that contains the preimage of `V \ W`.  Then a class over `W` that dies in `W` is the boundary of a
class of the tubes modulo the part over `W`, and this class dies in `V`.

## Main results

* `HandleCalculus.Gompf.exists_relConnecting_eq`, `HandleCalculus.Gompf.exists_relInclusion_eq`: the
  four lemmas on the kernels of a map of triples.
* `HandleCalculus.Gompf.relInclusion_excision_bijective`: excision for two open sets.
* `HandleCalculus.Gompf.exists_tube_class`: the kernel comes from the tubes.
-/

open Canon Canon.EdgeTwist Set Function Topology Finsupp
open Published2.Links.LocalCoefficients (edgeTwist_ext pushTwisted_mem_within_iff)

noncomputable section

namespace HandleCalculus.Gompf

section Algebra

variable {R : Type*} [CommRing R] {C C' : ℕ → Type*} [∀ k, AddCommGroup (C k)]
  [∀ k, Module R (C k)] [∀ k, AddCommGroup (C' k)] [∀ k, Module R (C' k)]
  {d : ∀ k, C (k + 1) →ₗ[R] C k} {d' : ∀ k, C' (k + 1) →ₗ[R] C' k}
  (hd : ∀ k z, d k (d (k + 1) z) = 0) (hd' : ∀ k z, d' k (d' (k + 1) z) = 0)
  {T U S : ∀ k, Submodule R (C k)} {T' U' S' : ∀ k, Submodule R (C' k)}
  (hSU : ∀ k, S k ≤ U k) (hUT : ∀ k, U k ≤ T k) (hSU' : ∀ k, S' k ≤ U' k)
  (hUT' : ∀ k, U' k ≤ T' k) (f : ∀ k, C k →ₗ[R] C' k) (hT : ∀ k, ∀ z ∈ T k, f k z ∈ T' k)
  (hU : ∀ k, ∀ z ∈ U k, f k z ∈ U' k) (hS : ∀ k, ∀ z ∈ S k, f k z ∈ S' k)
  (hf : ∀ k z, f k (d k z) = d' k (f (k + 1) z)) {k : ℕ}

include hd hd' hSU hUT hSU' hUT' in
/-- A class of `U` that dies under `f` is the boundary of a class of `T` modulo `U` that dies under
`f`, when `f` is an isomorphism on the homology of `T`. -/
theorem exists_relConnecting_eq (hsurj : Surjective (relMap f hT hS hf (k + 1)))
    (hinj : Injective (relMap f hT hS hf k)) {b : RelHomology d U S k}
    (hb : relMap f hU hS hf k b = 0) : ∃ c : RelHomology d T U (k + 1),
      relConnecting hd T U S k c = b ∧ relMap f hT hU hf (k + 1) c = 0 := by
  have h1 : relInclusion (d := d) (S := S) hUT (fun _ => le_rfl) k b = 0 := hinj <| by
    rw [map_zero]
    obtain ⟨b, rfl⟩ := relClass_surjective b
    exact congrArg (relInclusion (d := d') (S := S') hUT' (fun _ => le_rfl) k) hb
  obtain ⟨c, rfl⟩ := (exact_connecting_inclusion hd hSU hUT k b).1 h1
  have h2 : relConnecting hd' T' U' S' k (relMap f hT hU hf (k + 1) c) = 0 := by
    obtain ⟨c, rfl⟩ := relClass_surjective c
    refine Eq.trans ?_ hb
    simp only [relConnecting_relClass, relMap_relClass]
    congr 2
    exact (hf _ _).symm
  obtain ⟨e, he⟩ := (exact_projection_connecting hd' hSU' hUT' k _).1 h2
  obtain ⟨e, rfl⟩ := hsurj e
  refine ⟨c - relInclusion (d := d) (T := T) (fun _ => le_rfl) hSU (k + 1) e, ?_, ?_⟩
  · rw [map_sub, sub_eq_self]
    exact (exact_projection_connecting hd hSU hUT k _).2 ⟨e, rfl⟩
  · rw [map_sub, sub_eq_zero, ← he]
    obtain ⟨e, rfl⟩ := relClass_surjective e
    rfl

include hd hd' hSU hUT hSU' hUT' in
/-- A class of `T` modulo `S` that dies under `f` comes from a class of `U` modulo `S` that dies
under `f`, when `f` is an isomorphism on the homology of `T` modulo `U`. -/
theorem exists_relInclusion_eq (hsurj : Surjective (relMap f hT hU hf (k + 1)))
    (hinj : Injective (relMap f hT hU hf k)) {a : RelHomology d T S k}
    (ha : relMap f hT hS hf k a = 0) : ∃ b : RelHomology d U S k,
      relInclusion (d := d) (S := S) hUT (fun _ => le_rfl) k b = a ∧ relMap f hU hS hf k b = 0 := by
  have h1 : relInclusion (d := d) (T := T) (fun _ => le_rfl) hSU k a = 0 := hinj <| by
    rw [map_zero]
    obtain ⟨a, rfl⟩ := relClass_surjective a
    exact congrArg (relInclusion (d := d') (T := T') (fun _ => le_rfl) hSU' k) ha
  obtain ⟨b, rfl⟩ := (exact_inclusion_projection hd hSU hUT k a).1 h1
  have h2 : relInclusion (d := d') (S := S') hUT' (fun _ => le_rfl) k
      (relMap f hU hS hf k b) = 0 := by
    obtain ⟨b, rfl⟩ := relClass_surjective b
    exact ha
  obtain ⟨e, he⟩ := (exact_connecting_inclusion hd' hSU' hUT' k _).1 h2
  obtain ⟨e, rfl⟩ := hsurj e
  refine ⟨b - relConnecting hd T U S k e, ?_, ?_⟩
  · rw [map_sub, sub_eq_self]
    exact (exact_connecting_inclusion hd hSU hUT k _).2 ⟨e, rfl⟩
  · rw [map_sub, sub_eq_zero, ← he]
    obtain ⟨e, rfl⟩ := relClass_surjective e
    simp only [relConnecting_relClass, relMap_relClass]
    congr 2
    exact (hf _ _).symm

end Algebra

section Pairs

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {R : Type}
  [CommRing R] {k : ℕ}

/-- **Excision** for two open sets `U` and `V` with union `W`. -/
theorem relInclusion_excision_bijective (θ : EdgeTwist X R) {U V W : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hW : U ∪ V = W) (k : ℕ) :
    Bijective (relInclusion (d := θ.boundary) (T := twistedWithin R V)
      (S := twistedWithin R (U ∩ V)) (S₂ := twistedWithin R U) (T₂ := twistedWithin R W)
      (fun _ => twistedWithin_mono (hW ▸ subset_union_right))
      (fun _ => twistedWithin_mono inter_subset_left) k) := by
  subst hW
  have h : Bijective (relInclusion (d := θ.boundary) (S := twistedWithin R U)
      (S₂ := twistedWithin R U) (T := fun k => twistedWithin R U k ⊔ twistedWithin R V k)
      (T₂ := twistedWithin R (U ∪ V)) (fun _ => sup_le (twistedWithin_mono subset_union_left)
        (twistedWithin_mono subset_union_right)) (fun _ => le_rfl) k) := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
      obtain ⟨⟨z, hz⟩, rfl⟩ := relClass_surjective a
      rw [relInclusion_relClass, relClass_eq_zero] at ha
      obtain ⟨w, hw, h⟩ := ha
      have hdw : θ.boundary k w ∈ twistedWithin R U k ⊔ twistedWithin R V k := by
        have := sub_mem (mem_of_mem_relCycles hz) (Submodule.mem_sup_left h)
        rwa [sub_sub_cancel] at this
      obtain ⟨u, hu, v, hv, w', -, rfl⟩ := θ.exists_add_boundary_eq hU hV hw hdw
      refine relClass_eq_zero.2 ⟨u + v, Submodule.add_mem_sup hu hv, ?_⟩
      rwa [map_add _ (u + v), θ.boundary_boundary, add_zero] at h
    · intro b
      obtain ⟨⟨z, hz⟩, rfl⟩ := relClass_surjective b
      cases k with
      | zero => exact ⟨relClass _ _ _ 0 ⟨z, EdgeTwist.twistedWithin_union_zero U V hz⟩, rfl⟩
      | succ k =>
        obtain ⟨u, hu, v, hv, w, hw, rfl⟩ := θ.exists_add_boundary_eq hU hV hz.1
          (Submodule.mem_sup_left hz.2)
        have h0 : θ.boundary k (u + v + θ.boundary (k + 1) w) = θ.boundary k (u + v) := by
          rw [map_add _ (u + v), θ.boundary_boundary, add_zero]
        refine ⟨relClass _ _ _ (k + 1) ⟨u + v, Submodule.add_mem_sup hu hv, ?_⟩, ?_⟩
        · change θ.boundary k (u + v) ∈ twistedWithin R U k
          exact h0.subst (motive := (· ∈ twistedWithin R U k)) hz.2
        · rw [relInclusion_relClass]
          refine relClass_eq ⟨-w, neg_mem hw, ?_⟩
          simp
  have := h.comp (θ.excision_sup_bijective U V k)
  refine (congrArg Bijective (funext fun a => ?_)).mp this
  obtain ⟨a, rfl⟩ := relClass_surjective a
  rfl

/-- A map that restricts to a homeomorphism of a subset onto a subset induces an isomorphism of the
homology of these subsets modulo smaller ones. -/
theorem pushPair_bijective_of_homeomorph (η : EdgeTwist Y R) (f : C(X, Y)) {A : Set X} {A' : Set Y}
    (e : A ≃ₜ A') (he : ∀ x, (e x : Y) = f x) {B : Set X} {B' : Set Y} (hA : MapsTo f A A')
    (hB : MapsTo f B B') (hBA : ∀ x ∈ A, f x ∈ B' → x ∈ B) (k : ℕ) :
    Bijective (pushPair η f hA hB k) := by
  have h1 : f.comp (subtypeInclusion A) = (subtypeInclusion A').comp ⟨e, e.continuous⟩ :=
    ContinuousMap.ext fun x => (he x).symm
  refine relMap_bijective (σ := RingHom.id R) (pushTwisted R f)
    (fun _ _ hc => pushTwisted_mem_within f hA hc) (fun _ _ hc => pushTwisted_mem_within f hB hc)
    (fun _ => η.boundary_pushTwisted f) (fun _ _ hz => EdgeTwist.boundary_mem_within _ hz)
    (fun _ _ hz => η.boundary_mem_within hz) (fun k y hy => ?_) (fun k x hx hx' => ?_) k
  · obtain ⟨y, rfl⟩ := exists_pushTwisted_eq hy
    refine ⟨pushTwisted R ((subtypeInclusion A).comp ⟨e.symm, e.symm.continuous⟩) k y,
      pushTwisted_mem_within (A := univ) _ (fun x _ => (e.symm x).2)
        (by rw [twistedWithin_univ]; trivial), ?_⟩
    refine (congrArg (· ∈ twistedWithin R B' k) (sub_eq_zero.2 ?_)).mpr (zero_mem _)
    rw [← pushTwisted_comp, ← ContinuousMap.comp_assoc, h1]
    congr 2
    exact ContinuousMap.ext fun x => congrArg Subtype.val (e.apply_symm_apply x)
  · obtain ⟨x, rfl⟩ := exists_pushTwisted_eq hx
    rw [← pushTwisted_comp, h1, pushTwisted_comp, pushTwisted_mem_within_iff] at hx'
    have h2 : pushTwisted R ((subtypeInclusion A).comp ⟨e.symm, e.symm.continuous⟩) k
        (pushTwisted R ⟨e, e.continuous⟩ k x) = pushTwisted R (subtypeInclusion A) k x := by
      rw [← pushTwisted_comp]
      congr 2
      exact ContinuousMap.ext fun x => congrArg Subtype.val (e.symm_apply_apply x)
    rw [← h2]
    refine pushTwisted_mem_within _ (fun y hy => hBA _ (e.symm y).2 ?_) hx'
    exact (he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply y)) ▸ hy

end Pairs


section Tube

variable {X Y T : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
  {R : Type} [CommRing R] (η : EdgeTwist Y R) (f : C(X, Y)) {O U V W : Set Y} {B : Set T}

/-- Modulo an open set off which the map is locally a homeomorphism nothing happens to homology. -/
theorem pushPair_univ_bijective (hU : IsOpen U) (hO : IsOpen O) (hUO : U ∪ O = univ)
    (he : IsHomeomorph (O.restrictPreimage f)) (k : ℕ) :
    Bijective (pushPair η f (mapsTo_univ f univ) (mapsTo_preimage f U) k) := by
  have h1 := relInclusion_excision_bijective η hU hO hUO k
  have h2 := relInclusion_excision_bijective (η.comap f) (hU.preimage f.continuous)
    (hO.preimage f.continuous) (congrArg (f ⁻¹' ·) hUO) k
  have h3 := pushPair_bijective_of_homeomorph η f (he.homeomorph (O.restrictPreimage f))
    (fun _ => rfl) (B := f ⁻¹' U ∩ f ⁻¹' O) (B' := U ∩ O) (fun _ hx => hx) (fun _ hx => hx)
    (fun _ _ hx => hx) k
  refine (Bijective.of_comp_iff _ h2).1 ((congrArg Bijective (funext fun a => ?_)).mp (h1.comp h3))
  obtain ⟨a, rfl⟩ := relClass_surjective a
  rfl

/-- The map on the homology of subsets that a continuous map induces. -/
def pushSubset (θ : EdgeTwist Y R) (f : C(X, Y)) {A : Set X} {A' : Set Y} (hA : MapsTo f A A')
    (k : ℕ) : (θ.comap f).Homology A k →ₗ[R] θ.Homology A' k :=
  relMap (pushTwisted R f) (fun _ _ hc => pushTwisted_mem_within f hA hc)
    (fun _ c hc => by rw [(Submodule.mem_bot R).1 hc, map_zero]; exact zero_mem _)
    (fun _ => θ.boundary_pushTwisted f) k

/-- The homology of an embedded space is that of its range. -/
theorem pushSubset_bijective (θ : EdgeTwist X R) {e : C(T, X)} (he : IsEmbedding e) {A : Set X}
    (hA : range e = A) (k : ℕ) : Bijective (pushSubset θ e (A := univ) (A' := A)
      (fun p _ => hA ▸ mem_range_self p) k) := by
  subst hA
  exact θ.comapRangeMap_bijective he k

/-- The boundary of a class of a pair. -/
abbrev pairBoundary (θ : EdgeTwist X R) (A B : Set X) (k : ℕ) :
    θ.PairHomology A B (k + 1) →ₗ[R] θ.Homology B k :=
  relConnecting (fun _ => θ.boundary_boundary) (twistedWithin R A) (twistedWithin R B)
    (fun _ => ⊥) k

/-- **The kernel over an open set comes from the tubes.**  The tubes are `V` and the range of `t`,
and over `O` the map is a homeomorphism. -/
theorem exists_tube_class (hW : IsOpen W) (hV : IsOpen V) (hO : IsOpen O)
    (hcov : W ∪ V ∪ O = univ) (he : IsHomeomorph (O.restrictPreimage f)) {t : C(T, X)}
    (ht : IsOpenEmbedding t) (hA : MapsTo (f.comp t) univ V) (hB : MapsTo (f.comp t) B (W ∩ V))
    (hB' : MapsTo t B (f ⁻¹' W)) (hBW : ∀ q, f (t q) ∈ W → q ∈ B)
    (htf : ∀ x, f x ∈ V → f x ∉ W → x ∈ range t) (hT : ∀ k, Bijective (η.pushHomology f k))
    {k : ℕ} {x : (η.comap f).Homology (f ⁻¹' W) k}
    (hx : pushSubset η f (mapsTo_preimage f W) k x = 0) :
    ∃ b : ((η.comap f).comap t).PairHomology univ B (k + 1),
      pushPair η (f.comp t) hA hB (k + 1) b = 0 ∧
        pushSubset (η.comap f) t hB' k (pairBoundary _ univ B k b) = x := by
  -- the class bounds in `X`, relative to the part over `W`
  obtain ⟨c, hc, hc0⟩ := exists_relConnecting_eq (fun _ => EdgeTwist.boundary_boundary _)
    (fun _ => EdgeTwist.boundary_boundary _) (T := twistedWithin R univ)
    (T' := twistedWithin R univ) (U' := twistedWithin R W) (S' := fun _ => ⊥) (fun _ => bot_le)
    (fun _ => twistedWithin_mono (subset_univ _)) (fun _ => bot_le)
    (fun _ => twistedWithin_mono (subset_univ _)) (pushTwisted R f)
    (fun _ _ hc => pushTwisted_mem_within f (mapsTo_univ _ _) hc)
    (fun _ _ hc => pushTwisted_mem_within f (mapsTo_preimage f W) hc)
    (fun _ c hc => by rw [(Submodule.mem_bot R).1 hc, map_zero]; exact zero_mem _)
    (fun _ => η.boundary_pushTwisted f) (hT (k + 1)).2 (hT k).1 hx
  -- it comes from the part over `W` and the tubes
  have hb := pushPair_univ_bijective η f (hW.union hV) hO hcov he
  obtain ⟨c₁, rfl, hc₁⟩ := exists_relInclusion_eq (fun _ => EdgeTwist.boundary_boundary _)
    (fun _ => EdgeTwist.boundary_boundary _) (T := twistedWithin R univ)
    (T' := twistedWithin R univ) (U := twistedWithin R (f ⁻¹' (W ∪ V)))
    (U' := twistedWithin R (W ∪ V)) (S' := twistedWithin R W)
    (fun _ => twistedWithin_mono (preimage_mono subset_union_left))
    (fun _ => twistedWithin_mono (subset_univ _)) (fun _ => twistedWithin_mono subset_union_left)
    (fun _ => twistedWithin_mono (subset_univ _)) (pushTwisted R f)
    (fun _ _ hc => pushTwisted_mem_within f (mapsTo_univ _ _) hc)
    (fun _ _ hc => pushTwisted_mem_within f (mapsTo_preimage f (W ∪ V)) hc)
    (fun _ _ hc => pushTwisted_mem_within f (mapsTo_preimage f W) hc)
    (fun _ => η.boundary_pushTwisted f) (hb (k + 1 + 1)).2 (hb (k + 1)).1 hc0
  -- and from the tubes
  have hX : f ⁻¹' W ∪ range t = f ⁻¹' (W ∪ V) := by
    refine Subset.antisymm (union_subset (preimage_mono subset_union_left) ?_) fun y hy => ?_
    · rintro _ ⟨q, rfl⟩
      exact .inr (hA (mem_univ q))
    · by_cases h : f y ∈ W
      exacts [.inl h, .inr (htf y (hy.resolve_left h) h)]
  have hftR : MapsTo f (range t) V := by
    rintro _ ⟨q, rfl⟩
    exact hA (mem_univ q)
  obtain ⟨c₂, rfl⟩ := (relInclusion_excision_bijective (η.comap f) (hW.preimage f.continuous)
    ht.isOpen_range hX (k + 1)).2 c₁
  have hc₂ : pushPair η f hftR (B := f ⁻¹' W ∩ range t) (B' := W ∩ V)
      (fun x hx => ⟨hx.1, hftR hx.2⟩) (k + 1) c₂ = 0 := by
    refine (relInclusion_excision_bijective η hW hV rfl (k + 1)).1 ?_
    rw [map_zero, ← hc₁]
    obtain ⟨c₂, rfl⟩ := relClass_surjective c₂
    rfl
  obtain ⟨b, rfl⟩ := (pushPair_bijective_of_homeomorph (η.comap f) t
    ((Homeomorph.Set.univ _).trans ht.isEmbedding.toHomeomorph) (fun _ => rfl)
    (B := B) (B' := f ⁻¹' W ∩ range t) (fun q _ => mem_range_self q)
    (fun q hq => ⟨hB' hq, mem_range_self q⟩) (fun q _ h => hBW q h.1) (k + 1)).2 c₂
  refine ⟨b, ?_, ?_⟩
  · rw [← hc₂]
    obtain ⟨b, rfl⟩ := relClass_surjective b
    exact congrArg (relClass _ _ _ (k + 1)) (Subtype.ext (pushTwisted_comp f t b.1))
  · rw [← hc]
    obtain ⟨b, rfl⟩ := relClass_surjective b
    exact congrArg (relClass _ _ _ k) (Subtype.ext ((η.comap f).boundary_pushTwisted t b.1))

end Tube

end HandleCalculus.Gompf
