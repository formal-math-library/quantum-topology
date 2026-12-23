/-
The vertex-and-edge factor does not depend on the frame.
-/
import Canon.Lemmas.FurtherTheory.ShadowFrames.FrameNodes

/-!
# Independence of the frame

Dual families at the edges of one frame, relisted, are dual families at the edges of any other,
whichever end is first.  As relisting keeps the values of the vertices, the vertex-and-edge factor
of a colouring is the same for all frames.

## Main results

* `FurtherTheory.ShadowFrames.vertexEdgeFactor_eq_of_frames`
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow TensorNetwork Set

noncomputable section

namespace FurtherTheory.ShadowFrames

open Geometry Geometry.SimplicialComplex

universe w v u

/-- Dual families carried by surjections that keep the pairing are dual families. -/
theorem isDualPair_of_surjective {k X Y X' Y' : Type*} [CommRing k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [AddCommGroup X'] [Module k X'] [AddCommGroup Y'] [Module k Y']
    {κ : Type*} [Fintype κ] {p : X →ₗ[k] Y →ₗ[k] k} {b : κ → X} {b' : κ → Y}
    (h : IsDualPair p b b') {q : X' →ₗ[k] Y' →ₗ[k] k} (A : X →ₗ[k] X') (B : Y →ₗ[k] Y')
    (hA : Function.Surjective A) (hB : Function.Surjective B)
    (hq : ∀ x y, q (A x) (B y) = p x y) : IsDualPair q (A ∘ b) (B ∘ b') := by
  constructor
  · intro x'
    obtain ⟨x, rfl⟩ := hA x'
    conv_rhs => rw [← h.1 x]
    simp [hq]
  · intro y'
    obtain ⟨y, rfl⟩ := hB y'
    conv_rhs => rw [← h.2 y]
    simp [hq]

/-- Dual families in the other order are dual families of the reversed pairing. -/
theorem isDualPair_flip {k X Y : Type*} [CommRing k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] {κ : Type*} [Fintype κ] {p : X →ₗ[k] Y →ₗ[k] k} {b : κ → X}
    {b' : κ → Y} (h : IsDualPair p b b') : IsDualPair p.flip b' b :=
  ⟨fun y => by simpa using h.2 y, fun x => by simpa using h.1 x⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] {k : Type w} [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {ι : Type*} {V : ι → C} {r : ι → k} {θ : 𝟭 C ≅ 𝟭 C} {E : Type*}

section Relist

variable [DecidableEq E] (hθ : IsRibbon θ) (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i))
  (hr : ∀ i, r i ≠ 0)

include hθ h hr

/-- Two opposite germs, each relisted along its own points, keep their pairing. -/
theorem multiplicityPairing_relist_mirror {l l' : E → ι × Bool} {p q p' q' : Fin 3 → E}
    (hp : Function.Injective p) (hq : Function.Injective q) (hpq : ∀ i, q i ∈ Set.range p)
    (hp' : p' = ![p 2, p 1, p 0]) (hq' : q' = ![q 2, q 1, q 0])
    (hl : ∀ i, l' (p i) = negLeg (l (p i)))
    (f : multiplicitySpace V (l (p 0)) (l (p 1)) (l (p 2)))
    (g : multiplicitySpace V (l' (p' 0)) (l' (p' 1)) (l' (p' 2))) :
    multiplicityPairing k θ V (relist k V r l p q f) (recast V (relist k V r l' p' q' g)) =
      multiplicityPairing k θ V f (recast V g) := by
  subst hp' hq'
  refine Eq.trans ?_ (multiplicityPairing_relist hθ h hr l hp hq hpq f (recast V g))
  congr 1
  refine (relist_recast (k := k) (V := V) (r := r) (leg' := fun x => negLeg (l x))
    (q := ![q 2, q 1, q 0]) (fun i => ?_) ?_ ?_ (fun i => ?_) g).symm
  · fin_cases i <;> simp [hl]
  · intro i j e; fin_cases i <;> fin_cases j <;> simp_all [hp.eq_iff]
  · intro i j e; fin_cases i <;> fin_cases j <;> simp_all [hq.eq_iff]
  · have : ∀ x ∈ Set.range p, x ∈ Set.range ![p 2, p 1, p 0] := by
      rintro _ ⟨j, rfl⟩; fin_cases j <;> simp
    fin_cases i <;> exact this _ (hpq _)

/-- Relisting after moving to equal legs is onto. -/
theorem surjective_relistLinear (leg : E → ι × Bool) {p q : Fin 3 → E} (hp : Function.Injective p)
    (hq : Function.Injective q) (hpq : ∀ i, q i ∈ Set.range p) (hqp : ∀ i, p i ∈ Set.range q)
    {x y z : ι × Bool} (hx : x = leg (p 0)) (hy : y = leg (p 1)) (hz : z = leg (p 2)) :
    Function.Surjective (relistLinear V k r leg p q (x := x) (y := y) (z := z)) := by
  subst hx hy hz
  intro f
  refine ⟨relist k V r leg q p f, ?_⟩
  simp only [relistLinear, LinearMap.coe_comp, Function.comp_apply, IsLinearMap.mk'_apply,
    recast_self]
  rw [relist_relist hθ h hr leg hq hp hq hqp hpq]
  exact relist_self _ _ _

end Relist

variable [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}

omit [DecidableEq E] in
/-- Singular edges have no first point. -/
theorem isSingularEdge_symm {w x : E} (h : T.IsSingularEdge w x) : T.IsSingularEdge x w := by
  refine ⟨h.1.symm, ?_⟩
  simpa only [and_comm (a := x ∈ _)] using h.2

variable [IsFusion k C] {ε : T.RegionOrientation} {col : Finset E → ι}

/-- The edge of a frame that is an edge of another, first end or second. -/
def frameEdge (F G : T.GermFrame) (e : FirstEnds G) : FirstEnds F :=
  haveI := Classical.propDecidable (F.isFirst e.1.1 e.1.2)
  if h : F.isFirst e.1.1 e.1.2 then ⟨e.1, e.2.1, h⟩
  else ⟨(e.1.2, e.1.1), isSingularEdge_symm e.2.1, by
    by_contra h'
    exact h ((F.isFirst_spec _ _ e.2.1).2 h')⟩

omit [IsFusion k C] in
theorem frameEdge_bijective (F G : T.GermFrame) : Function.Bijective (frameEdge F G) := by
  classical
  refine ⟨fun e e' he => ?_, fun e => ?_⟩
  · have h₁ := (G.isFirst_spec _ _ e.2.1).1 e.2.2
    simp only [frameEdge] at he
    split_ifs at he <;> simp only [Subtype.mk.injEq, Prod.mk.injEq] at he
    · exact Subtype.ext (Prod.ext (congrArg Prod.fst he) (congrArg Prod.snd he))
    · exact absurd e'.2.2 (by simpa [he] using h₁)
    · exact absurd e'.2.2 (by simpa [← he] using h₁)
    · exact Subtype.ext (Prod.ext he.2 he.1)
  · by_cases h : G.isFirst e.1.1 e.1.2
    · refine ⟨⟨e.1, e.2.1, h⟩, ?_⟩
      simp [frameEdge, e.2.2]
    · refine ⟨⟨(e.1.2, e.1.1), isSingularEdge_symm e.2.1, by
        by_contra h'
        exact h ((G.isFirst_spec _ _ e.2.1).2 h')⟩, ?_⟩
      simp [frameEdge, (F.isFirst_spec _ _ e.2.1).1 e.2.2]

omit [IsFusion k C] in
/-- The triangles at the two ends of an edge are the same. -/
theorem side_mem_swap (F G : T.GermFrame) {w x : E} (h : T.IsSingularEdge w x)
    (i : Fin 3) : G.side w x i ∈ Set.range (F.side x w) := by
  refine ((F.side_spec x w (isSingularEdge_symm h)).2 _).1 ?_
  obtain ⟨h₁, h₂, h₃, h₄⟩ := isOrderedFace_triple.1 (isOrderedFace_side G h i)
  exact isOrderedFace_triple.2 ⟨h₁.symm, h₃, h₂, by rwa [Finset.insert_comm]⟩

omit [AddCommGroup E] [Module ℝ E] [DecidableEq E] in
/-- A reversed listing is a listing. -/
theorem injective_revListing {p : Fin 3 → E} (hp : Function.Injective p) :
    Function.Injective ![p 2, p 1, p 0] := fun i j e => by
  fin_cases i <;> fin_cases j <;> simp_all [hp.eq_iff]

omit [AddCommGroup E] [Module ℝ E] [DecidableEq E] in
/-- A reversed listing lists the same points. -/
theorem range_revListing (p : Fin 3 → E) : Set.range ![p 2, p 1, p 0] = Set.range p := by
  refine Set.Subset.antisymm ?_ ?_ <;> rintro _ ⟨j, rfl⟩ <;> fin_cases j <;> simp

section Families

variable (F G : T.GermFrame)

open Classical in
/-- The vector at the first end of an edge of `G` that two vectors of an edge of `F` give. -/
def reframeFirst (e : FirstEnds G) (d : FirstEnds F) (u : firstSpace V ε F col d)
    (u' : secondSpace V ε F col d) : firstSpace V ε G col e :=
  if F.isFirst e.1.1 e.1.2 then
    relistLinear V k r (germLeg ε col e.1.1 e.1.2) (F.side e.1.1 e.1.2) (G.side e.1.1 e.1.2) u
  else
    relistLinear V k r (germLeg ε col e.1.1 e.1.2)
      ![F.side e.1.2 e.1.1 2, F.side e.1.2 e.1.1 1, F.side e.1.2 e.1.1 0] (G.side e.1.1 e.1.2) u'

open Classical in
/-- The vector at the second end of an edge of `G` that two vectors of an edge of `F` give. -/
def reframeSecond (e : FirstEnds G) (d : FirstEnds F) (u : firstSpace V ε F col d)
    (u' : secondSpace V ε F col d) : secondSpace V ε G col e :=
  if F.isFirst e.1.1 e.1.2 then
    ((isLinearMap_recast V).mk'.comp (relistLinear V k r (germLeg ε col e.1.2 e.1.1)
      ![F.side e.1.1 e.1.2 2, F.side e.1.1 e.1.2 1, F.side e.1.1 e.1.2 0]
      ![G.side e.1.1 e.1.2 2, G.side e.1.1 e.1.2 1, G.side e.1.1 e.1.2 0])) u'
  else
    ((isLinearMap_recast V).mk'.comp (relistLinear V k r (germLeg ε col e.1.2 e.1.1)
      (F.side e.1.2 e.1.1) ![G.side e.1.1 e.1.2 2, G.side e.1.1 e.1.2 1, G.side e.1.1 e.1.2 0])) u

variable (hθ : IsRibbon θ) (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr : ∀ i, r i ≠ 0)

include hθ h hr

omit [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] hθ h hr in
/-- Moving a relisted vector of a second end back. -/
theorem surjective_recast_reversed {w x : E} (hs : T.IsSingularEdge w x) :
    Function.Surjective (recast V : multiplicitySpace V
        (germLeg ε col x w (G.side w x 2)) (germLeg ε col x w (G.side w x 1))
        (germLeg ε col x w (G.side w x 0)) →
      multiplicitySpace V (negLeg (germLeg ε col w x (G.side w x 2)))
        (negLeg (germLeg ε col w x (G.side w x 1)))
          (negLeg (germLeg ε col w x (G.side w x 0)))) := by
  intro y
  have e := fun i => germLeg_swap ε col (isOrderedFace_side G hs i)
  refine ⟨recast V y, ?_⟩
  rw [recast_recast (e 2).symm (e 1).symm (e 0).symm]
  exact recast_self V _

theorem isDualPair_reframe (e : FirstEnds G) (d : FirstEnds F) (hd : d = frameEdge F G e)
    {κ : Type*} [Fintype κ] {b : κ → firstSpace V ε F col d} {b' : κ → secondSpace V ε F col d}
    (hb : IsDualPair (edgeForm k θ V ε F col d) b b') :
    IsDualPair (edgeForm k θ V ε G col e)
      (fun i => reframeFirst (k := k) (r := r) F G e d (b i) (b' i))
      fun i => reframeSecond (k := k) (r := r) F G e d (b i) (b' i) := by
  classical
  obtain ⟨⟨w, x⟩, hs, hG⟩ := e
  have neg : ∀ {w x : E}, T.IsSingularEdge w x → ∀ (P : T.GermFrame) i,
      germLeg ε col x w (P.side w x i) = negLeg (germLeg ε col w x (P.side w x i)) :=
    fun hs P i => germLeg_swap ε col (isOrderedFace_side P hs i)
  by_cases hF : F.isFirst w x
  · rw [frameEdge, dif_pos hF] at hd
    subst hd
    simp only [reframeFirst, reframeSecond, hF, if_true]
    refine isDualPair_of_surjective hb _ _ ?_ ?_ ?_
    · exact surjective_relistLinear hθ h hr _ (F.side_spec w x hs).1 (G.side_spec w x hs).1
        (side_mem F G hs) (side_mem G F hs) rfl rfl rfl
    · refine (surjective_recast_reversed G hs).comp (surjective_relistLinear hθ h hr _
        (injective_revListing (F.side_spec w x hs).1) (injective_revListing (G.side_spec w x hs).1)
        (fun i => ?_) (fun i => ?_) (neg hs F 2).symm (neg hs F 1).symm (neg hs F 0).symm)
      · rw [range_revListing]; fin_cases i <;> exact side_mem F G hs _
      · rw [range_revListing]; fin_cases i <;> exact side_mem G F hs _
    · intro f g
      simp only [edgeForm, ← multiplicityPairing_eq_pairForm, relistLinear, LinearMap.coe_comp,
        Function.comp_apply, IsLinearMap.mk'_apply, recast_self]
      rw [multiplicityPairing_relist_mirror hθ h hr (l' := germLeg ε col x w) (F.side_spec w x hs).1
        (G.side_spec w x hs).1 (side_mem F G hs) rfl rfl (neg hs F)]
      erw [recast_recast (neg hs F 2).symm (neg hs F 1).symm (neg hs F 0).symm, recast_self]
  · rw [frameEdge, dif_neg hF] at hd
    subst hd
    simp only [reframeFirst, reframeSecond, hF, if_false]
    refine isDualPair_of_surjective (isDualPair_flip hb) _ _ ?_ ?_ ?_
    · refine surjective_relistLinear hθ h hr _
        (injective_revListing (F.side_spec x w (isSingularEdge_symm hs)).1)
        (G.side_spec w x hs).1 (fun i => ?_) (fun i => ?_)
        (neg (isSingularEdge_symm hs) F 2).symm (neg (isSingularEdge_symm hs) F 1).symm
        (neg (isSingularEdge_symm hs) F 0).symm
      · rw [range_revListing]; exact side_mem_swap F G hs i
      · fin_cases i <;> exact side_mem_swap G F (isSingularEdge_symm hs) _
    · refine (surjective_recast_reversed G hs).comp (surjective_relistLinear hθ h hr _
        (F.side_spec x w (isSingularEdge_symm hs)).1 (injective_revListing (G.side_spec w x hs).1)
        (fun i => ?_) (fun i => ?_) rfl rfl rfl)
      · fin_cases i <;> exact side_mem_swap F G hs _
      · rw [range_revListing]; exact side_mem_swap G F (isSingularEdge_symm hs) i
    · intro g f
      simp only [edgeForm, ← multiplicityPairing_eq_pairForm, relistLinear, LinearMap.coe_comp,
        Function.comp_apply, IsLinearMap.mk'_apply, recast_self, LinearMap.flip_apply]
      rw [multiplicityPairing_relist_mirror hθ h hr (l' := germLeg ε col x w)
        (injective_revListing (F.side_spec x w (isSingularEdge_symm hs)).1) (G.side_spec w x hs).1
        (fun i => by rw [range_revListing]; exact side_mem_swap F G hs i)
        (funext fun i => by fin_cases i <;> rfl) rfl (fun i => ?_)]
      · have e := neg (isSingularEdge_symm hs) F
        exact (multiplicityPairing_recast_symm hθ (e 2) (e 1) (e 0) _ _).trans
          (congrArg (multiplicityPairing k θ V f)
            ((recast_recast (e 2).symm (e 1).symm (e 0).symm g).trans (recast_self V g)))
      · have e := neg (isSingularEdge_symm hs) F
        fin_cases i <;> simp [e, negLeg]

omit [IsFusion k C] in
theorem germVectorOf_reframe (u : ∀ d, firstSpace V ε F col d)
    (u' : ∀ d, secondSpace V ε F col d) {φ : FirstEnds G → FirstEnds F}
    (hφ : ∀ e, φ e = frameEdge F G e) (w x : E) :
    germVectorOf k V r ε G col
        (fun e => reframeFirst (k := k) (r := r) F G e (φ e) (u (φ e)) (u' (φ e)))
        (fun e => reframeSecond (k := k) (r := r) F G e (φ e) (u (φ e)) (u' (φ e))) w x =
      frameTransfer V r ε F G col (germVectorOf k V r ε F col u u') w x := by
  classical
  simp only [frameTransfer]
  by_cases hs : T.IsSingularEdge w x
  swap
  · have : ¬T.IsSingularEdge x w := fun hh => hs (isSingularEdge_symm hh)
    simp only [germVectorOf, hs, this, false_and, dite_false]
    exact ((isLinearMap_relist V k r _ _ _).map_zero).symm
  by_cases hG : G.isFirst w x
  · simp only [germVectorOf, dif_pos (And.intro hs hG)]
    generalize hd : φ ⟨(w, x), hs, hG⟩ = d
    rw [hφ, eq_comm] at hd
    by_cases hF : F.isFirst w x
    · rw [frameEdge, dif_pos hF] at hd
      subst hd
      simp only [dif_pos (And.intro hs hF)]
      simp only [reframeFirst, hF, if_true, relistLinear,
        LinearMap.coe_comp, Function.comp_apply, IsLinearMap.mk'_apply, recast_self]
    · rw [frameEdge, dif_neg hF] at hd
      subst hd
      have hF' : F.isFirst x w := by
        by_contra h'
        exact hF ((F.isFirst_spec _ _ hs).2 h')
      simp only [hF, and_false, dite_false, dif_pos (And.intro (isSingularEdge_symm hs) hF'),
        reframeFirst, if_false, relistLinear, LinearMap.coe_comp, Function.comp_apply,
          IsLinearMap.mk'_apply]
      exact (relist_relist hθ h hr _
        (injective_revListing (F.side_spec x w (isSingularEdge_symm hs)).1)
        (F.side_spec w x hs).1 (G.side_spec w x hs).1
        (fun i => by rw [range_revListing]; exact side_mem_swap F F hs i)
        (side_mem F G hs) _).symm
  · have hG' : G.isFirst x w := by
      by_contra h'
      exact hG ((G.isFirst_spec _ _ hs).2 h')
    simp only [germVectorOf, hG, and_false, dite_false, dif_pos
      (And.intro (isSingularEdge_symm hs) hG')]
    have legs := fun i => germLeg_swap ε col (isOrderedFace_side G (isSingularEdge_symm hs) i)
    generalize hd : φ ⟨(x, w), (isSingularEdge_symm hs), hG'⟩ = d
    rw [hφ, eq_comm] at hd
    by_cases hF : F.isFirst x w
    · rw [frameEdge, dif_pos hF] at hd
      subst hd
      have hF' : ¬F.isFirst w x := (F.isFirst_spec _ _ (isSingularEdge_symm hs)).1 hF
      simp only [hF', and_false, dite_false, dif_pos (And.intro (isSingularEdge_symm hs) hF)]
      simp only [reframeSecond, hF,
        if_true, relistLinear, LinearMap.coe_comp, Function.comp_apply, IsLinearMap.mk'_apply]
      erw [recast_recast (legs 2) (legs 1) (legs 0), recast_self,
        relist_relist hθ h hr _
        (injective_revListing (F.side_spec x w (isSingularEdge_symm hs)).1)
        (injective_revListing (G.side_spec x w (isSingularEdge_symm hs)).1) (G.side_spec w x hs).1
        (fun i => by rw [range_revListing]; fin_cases i <;> 
          exact side_mem F G (isSingularEdge_symm hs) _)
        (fun i => by rw [range_revListing]; exact side_mem_swap G G hs i)]
      exact (relist_relist hθ h hr _
        (injective_revListing (F.side_spec x w (isSingularEdge_symm hs)).1)
        (F.side_spec w x hs).1 (G.side_spec w x hs).1
        (fun i => by rw [range_revListing]; exact side_mem_swap F F hs i)
        (side_mem F G hs) _).symm
    · rw [frameEdge, dif_neg hF] at hd
      subst hd
      have hF' : F.isFirst w x := by
        by_contra h'
        exact hF ((F.isFirst_spec _ _ (isSingularEdge_symm hs)).2 h')
      simp only [dif_pos (And.intro hs hF'), reframeSecond, hF, if_false, relistLinear,
        LinearMap.coe_comp, Function.comp_apply, IsLinearMap.mk'_apply, recast_self]
      erw [recast_recast (legs 2) (legs 1) (legs 0), recast_self]
      exact relist_relist hθ h hr _ (F.side_spec w x hs).1
        (injective_revListing (G.side_spec x w (isSingularEdge_symm hs)).1) (G.side_spec w x hs).1
        (fun i => by fin_cases i <;> exact side_mem_swap F G (isSingularEdge_symm hs) _)
        (fun i => by rw [range_revListing]; exact side_mem_swap G G hs i) _

end Families

variable (hθ : IsRibbon θ) (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr : ∀ i, r i ≠ 0)

include hθ h hr

/-- **The vertex-and-edge factor is the same for all frames.** -/
theorem vertexEdgeFactor_eq_of_frames (hT : T.faces.Finite)
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    (hcol : ∀ u s t, T.SameCorner u s t → col s = col t) (F G : T.GermFrame) :
    vertexEdgeFactor k θ V r ε G col = vertexEdgeFactor k θ V r ε F col := by
  classical
  have := finite_nodes hT
  have := finite_firstEnds hT F
  have := finite_firstEnds hT G
  let _ := Fintype.ofFinite (Nodes T)
  let _ := Fintype.ofFinite (FirstEnds F)
  let _ := Fintype.ofFinite (FirstEnds G)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  choose b' hb hdual using fun e : FirstEnds F =>
    exists_dual_multiplicityPairing V k θ
      (Module.Free.chooseBasis k (firstSpace V ε F col e))
  let b := fun e : FirstEnds F => Module.Free.chooseBasis k (firstSpace V ε F col e)
  let φ := Equiv.ofBijective _ (frameEdge_bijective F G)
  rw [vertexEdgeFactor_eq_sum hval
      (fun e i => reframeFirst (k := k) (r := r) F G e (φ e) (b (φ e) i) (b' (φ e) i))
      (fun e i => reframeSecond (k := k) (r := r) F G e (φ e) (b (φ e) i) (b' (φ e) i))
      (fun e => isDualPair_reframe F G hθ h hr e (φ e) rfl (hb (φ e))),
    vertexEdgeFactor_eq_sum hval (fun e => b e) b' fun e => hb e]
  refine Fintype.sum_equiv (Equiv.piCongrLeft
    (fun e => Module.Free.ChooseBasisIndex k (firstSpace V ε F col e)) φ) _ _ fun p => ?_
  set s := Equiv.piCongrLeft (fun e => Module.Free.ChooseBasisIndex k (firstSpace V ε F col e)) φ p
    with hs'
  have hp : p = fun e => s (φ e) :=
    funext fun e => (Equiv.piCongrLeft_apply_apply
      (fun e => Module.Free.ChooseBasisIndex k (firstSpace V ε F col e)) φ p e).symm
  refine Finset.prod_congr rfl fun n _ => ?_
  refine Eq.trans (nodeValue_congr n fun y => ?_) (nodeValue_frameTransfer hθ h hr hcol _ n)
  rw [hp]
  exact germVectorOf_reframe F G hθ h hr (fun d => b d (s d)) (fun d => b' d (s d))
    (fun e => rfl) _ y

end FurtherTheory.ShadowFrames

end
