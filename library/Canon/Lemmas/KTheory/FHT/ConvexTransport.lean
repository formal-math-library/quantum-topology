/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.FieldTransport
import Canon.Lemmas.KTheory.FHT.PointRestrict
import Canon.Lemmas.KTheory.Sections.ConvexBody

/-!
# Weights along a convex body

Let a twisting for a torus over coordinates map to a twisting that has a field of splitting
classes along these coordinates.  Over a compact convex body the restrictions of one class to the
points have the same weights along the field.

## Main definitions

* `KTheory.CompactOperatorBundle.TorusSplitting.push`: a splitting moved along a map of twistings.
* `KTheory.CompactOperatorBundle.SplittingClass.push`: the same for classes.

## Main results

* `KTheory.CompactOperatorBundle.IsSplittingField.push`: fields move along maps.
* `KTheory.CompactOperatorBundle.IsSplittingField.hasPointWeights_of_box`: weights along a box.
* `KTheory.CompactOperatorBundle.IsSplittingField.hasPointWeights_of_convex`: along a convex body.
-/

open Function Set Topology LieStrata
open scoped ZeroAtInfty

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {ι G X H P Δ X' P' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G X H P} {a : (ι → ℝ) → G}
  [Group Δ] [TopologicalSpace Δ] [TopologicalSpace X'] [MulAction Δ X'] [ContinuousSMul Δ X']
  [TopologicalSpace P'] [MulAction Δ P'] {τ' : CompactOperatorBundle Δ X' H P'}
  {a' : (ι → ℝ) → Δ} {inc : Δ →* G} {g : X' → X} {F : P' → P}
  (hb : IsBundleMapAlong inc τ' τ g F) (ha : ∀ y, inc (a' y) = a y)

/-- A splitting moved along a map of twistings. -/
def TorusSplitting.push (S : τ'.TorusSplitting a') : τ.TorusSplitting a where
  frame := F S.frame
  rep := S.rep
  continuous_rep := S.continuous_rep
  rep_add := S.rep_add
  rep_int := S.rep_int
  smul_frame y := by rw [← ha, ← hb.map_smul, S.smul_frame, hb.map_act]

/-- Moving along a map commutes with changes of frame. -/
theorem TorusSplitting.push_move (S : τ'.TorusSplitting a') (w : unitary (H →L[ℂ] H)) :
    (S.move w).push hb ha = (S.push hb ha).move w :=
  TorusSplitting.ext' (hb.map_act S.frame w) rfl

/-- A class moved along a map of twistings. -/
def SplittingClass.push : τ'.SplittingClass a' → τ.SplittingClass a :=
  Quotient.map (fun S => S.push hb ha) fun S T ⟨w, h⟩ => ⟨w, by rw [h, TorusSplitting.push_move]⟩

/-- The class of a moved splitting. -/
theorem SplittingClass.push_toClass (S : τ'.TorusSplitting a') :
    SplittingClass.push hb ha S.toClass = (S.push hb ha).toClass :=
  rfl

/-- The point of a moved class. -/
theorem SplittingClass.point_push (C : τ'.SplittingClass a') :
    (SplittingClass.push hb ha C).point = g C.point := by
  obtain ⟨S, rfl⟩ := C.exists_toClass_eq
  exact hb.proj_map S.frame

/-- **A field moved along a map of twistings is a field.** -/
theorem IsSplittingField.push {Z : Type*} [TopologicalSpace Z] {c : Z → X'} {s : Set Z}
    {Λ : Z → τ'.SplittingClass a'} (hΛ : IsSplittingField c s Λ) :
    IsSplittingField (fun z => g (c z)) s fun z => SplittingClass.push hb ha (Λ z) := by
  refine ⟨fun z hz => by rw [SplittingClass.point_push, hΛ.point_eq z hz], fun z hz => ?_⟩
  obtain ⟨N, S, hN, hS, hSe⟩ := hΛ.exists_family z hz
  exact ⟨N, fun x => (S x).push hb ha, hN,
    ⟨hb.continuous_map.comp hS.continuous_frame, hS.continuous_rep⟩,
    fun x => by rw [← hSe, SplittingClass.push_toClass]⟩

include hb ha in
/-- Over a point that the torus fixes every class comes from one over that point. -/
theorem exists_push_eq {x : X'} (hfix : ∀ y, a' y • x = x) {C : τ.SplittingClass a}
    (hC : C.point = g x) :
    ∃ C' : τ'.SplittingClass a', C'.point = x ∧ SplittingClass.push hb ha C' = C := by
  obtain ⟨S, rfl⟩ := C.exists_toClass_eq
  obtain ⟨q₁, rfl⟩ := τ'.surjective_proj x
  obtain ⟨u, hu⟩ := τ.exists_act_eq (F q₁) S.frame ((hb.proj_map q₁).trans hC.symm)
  have hinj : ∀ q q', τ'.proj q = τ'.proj q' → F q = F q' → q = q' := fun q q' hp h => by
    obtain ⟨v, rfl⟩ := τ'.exists_act_eq q q' hp
    rw [hb.map_act] at h
    exact ((τ'.act_eq_self_iff q v).2 ((τ.act_eq_self_iff (F q) v).1 h.symm)).symm
  have hF : F (τ'.act q₁ u) = S.frame := (hb.map_act q₁ u).trans hu
  let S' : τ'.TorusSplitting a' :=
    { frame := τ'.act q₁ u
      rep := S.rep
      continuous_rep := S.continuous_rep
      rep_add := S.rep_add
      rep_int := S.rep_int
      smul_frame := fun y => hinj _ _
        (by rw [τ'.proj_smul, τ'.proj_act, τ'.proj_act, τ'.proj_act, hfix])
        (by rw [hb.map_smul, hb.map_act _ (S.rep y), hF, ha, S.smul_frame]) }
  exact ⟨S'.toClass, τ'.proj_act q₁ u,
    congrArg TorusSplitting.toClass (TorusSplitting.ext' hF rfl)⟩

variable [Fintype ι] [IsTopologicalGroup Δ] [CompactSpace Δ] [T2Space Δ] [T2Space X']
  [LocallyCompactSpace X'] {κ : Type*} [Fintype κ] {j m : ℕ}

omit [Fintype ι] [T2Space X'] [LocallyCompactSpace X'] in
/-- The character of a class over a point at equal frames. -/
theorem character_pointEquiv_congr [Subsingleton X'] {q q' : P'} (h : q = q')
    (e : τ'.FrameExtension q) (e' : τ'.FrameExtension q')
    (he : τ'.frameHom q e = τ'.frameHom q' e') (hr : τ'.frameRep q e = τ'.frameRep q' e')
    (hj : j = 2 * m) (x : (τ'.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0) :
    equivariantK0.character e (τ'.pointEquiv q hj x).1 =
      equivariantK0.character e' (τ'.pointEquiv q' hj x).1 := by
  subst h
  rw [τ'.frameExtension_ext q he hr]

omit [Fintype ι] [IsTopologicalGroup Δ] [CompactSpace Δ] [T2Space Δ] [T2Space X']
  [LocallyCompactSpace X'] in
/-- A splitting at the frame of a part lifts the torus to the extension of this frame. -/
theorem exists_lift_eq {T : SubMulAction Δ X'} (q : τ'.frames T) {S : τ'.TorusSplitting a'}
    (hS : S.frame = q.1) (y : ι → ℝ) : ∃ e : (τ'.restrict T).FrameExtension q,
      (τ'.restrict T).frameHom q e = a' y ∧
        (τ'.restrict T).frameRep q e = (S.rep y : H →L[ℂ] H) := by
  refine ⟨(⟨(a' y, S.rep y), Subtype.ext ?_⟩ : (τ'.restrict T).frameSubgroup q), rfl, rfl⟩
  show a' y • q.1 = τ'.act q.1 (S.rep y)
  rw [← hS]
  exact S.smul_frame y

include hb ha in
omit [IsTopologicalGroup Δ] [CompactSpace Δ] [T2Space Δ] [T2Space X'] [LocallyCompactSpace X'] in
/-- Weights over a point from the character at the lifts of a splitting. -/
theorem hasPointWeights_of_splitting (hinc : Continuous inc) (hinj : Injective inc)
    {T : SubMulAction Δ X'} [Subsingleton T] {c : X} (hc : ∀ x ∈ T, g x = c) (q : τ'.frames T)
    (S : τ'.TorusSplitting a') (hS : S.frame = q.1)
    {y : equivariantK0 (1 : (τ'.restrict T).FrameExtension q →* (ℂ →ₐ[ℂ] ℂ))}
    {w : (ι → ℤ) →₀ ℤ} {C : τ.SplittingClass a} (hC : SplittingClass.push hb ha S.toClass = C)
    (h : ∀ v e, (τ'.restrict T).frameHom q e = a' v →
      (τ'.restrict T).frameRep q e = (S.rep v : H →L[ℂ] H) →
      equivariantK0.character e y = w.sum fun μ n => (n : ℂ) * weightExp μ v) :
    HasPointWeights a C inc (fun e => F e.1) q y w := by
  subst hC
  choose s hs using exists_lift_eq q hS
  exact (hb.isPointMap_restrict hinc hinj hc).hasPointWeights_of_section
    (S := S.push hb ha) (congrArg F hS) (s := s)
    (fun v => ⟨(congrArg inc (hs v).1).trans (ha v), (hs v).2⟩) fun v => h v _ (hs v).1 (hs v).2

/-- **Along a box the restrictions of one class have the same weights.** -/
theorem IsSplittingField.hasPointWeights_of_box [DecidableEq κ] {c : X' → κ → ℝ}
    {hG : ∀ (d : Δ) x, c (d • x) = c x} (hc : IsEmbedding c) {a₀ b₀ : κ → ℝ}
    (hrange : Icc a₀ b₀ ⊆ range c) (hsurj : Surjective a') (hinj : Injective inc)
    (hinc : Continuous inc) {γ : (κ → ℝ) → X'} (hγ : ∀ p ∈ Icc a₀ b₀, c (γ p) = p)
    {Λ' : (κ → ℝ) → τ'.SplittingClass a'} (hΛ' : IsSplittingField γ (Icc a₀ b₀) Λ')
    (hj : j = 2 * m) (u : τ'.BoxK hG j a₀ b₀) {p p' : κ → ℝ} (hp : p ∈ Icc a₀ b₀)
    (hp' : p' ∈ Icc a₀ b₀) [Subsingleton (boxSet hG p p)] [Subsingleton (boxSet hG p' p')]
    (q : τ'.frames (boxSet hG p p)) (q' : τ'.frames (boxSet hG p' p')) {w : (ι → ℤ) →₀ ℤ}
    {C C' : τ.SplittingClass a} (hC : SplittingClass.push hb ha (Λ' p) = C)
    (hC' : SplittingClass.push hb ha (Λ' p') = C')
    (hw : HasPointWeights a C inc (fun e => F e.1) q
      ((τ'.restrict (boxSet hG p p)).pointEquiv q hj
        ((τ'.boxRestriction hG hc.continuous).res hp.1 hp.2 u)).1 w) :
    HasPointWeights a C' inc (fun e => F e.1) q'
      ((τ'.restrict (boxSet hG p' p')).pointEquiv q' hj
        ((τ'.boxRestriction hG hc.continuous).res hp'.1 hp'.2 u)).1 w := by
  have hpt : ∀ {r : κ → ℝ}, r ∈ Icc a₀ b₀ → ∀ e : τ'.frames (boxSet hG r r),
      (Λ' r).point = τ'.proj e.1 := fun {r} hr e => by
    rw [hΛ'.point_eq r hr]
    refine hc.injective ((hγ r hr).trans ?_)
    exact le_antisymm e.2.1 e.2.2
  refine Exists.elim (exists_toClass_eq_and_frame_eq (hpt hp q)) fun S hS => ?_
  refine Exists.elim (exists_toClass_eq_and_frame_eq (hpt hp' q')) fun S' hS' => ?_
  refine hasPointWeights_of_splitting hb ha hinc hinj (T := boxSet hG p' p') (c := g (γ p'))
    (fun x hx => congrArg g (hc.injective ((le_antisymm hx.2 hx.1).trans (hγ p' hp').symm)))
    q' S' hS'.2 ((congrArg (SplittingClass.push hb ha) hS'.1).trans hC') fun y e' he' hr' => ?_
  refine Exists.elim (exists_lift_eq q hS.2 y) fun e he => ?_
  refine Eq.trans ?_ (hw (S.push hb ha)
    (((SplittingClass.push_toClass hb ha S).symm.trans (congrArg _ hS.1)).trans hC)
    (congrArg F hS.2) e y
    ((congrArg inc he.1).trans (ha y)) he.2)
  refine Eq.trans ?_ ((hΛ'.boxCharacter_res_eq (hG := hG) hsurj hc hrange hγ hj u hp' hp
    hS'.1 hS.1 y).trans ?_)
  · exact character_pointEquiv_congr (τ' := τ'.restrict (boxSet hG p' p')) (q := q')
      (q' := ⟨S'.frame, hS'.2 ▸ q'.2⟩) (Subtype.ext hS'.2.symm) _
      ((S'.restrict (T := boxSet hG p' p') (by
        rw [TorusSplitting.point, hS'.2]
        exact q'.2)).lift y)
      he' hr' hj _
  · exact character_pointEquiv_congr (τ' := τ'.restrict (boxSet hG p p))
      (q := ⟨S.frame, hS.2 ▸ q.2⟩) (q' := q) (Subtype.ext hS.2)
      ((S.restrict (T := boxSet hG p p) (by
        rw [TorusSplitting.point, hS.2]
        exact q.2)).lift y) _
      he.1.symm he.2.symm hj _

include hb in
omit [T2Space X'] [LocallyCompactSpace X'] [T2Space Δ] [CompactSpace Δ] in
/-- Over a convex body a field of the target is the image of a field on a box of coordinates. -/
theorem IsSplittingField.exists_push_eq_of_homeomorph [IsTopologicalGroup G]
    (hacont : Continuous a')
    (hadd : ∀ y y', a' (y + y') = a' y * a' y')
    (hint : ∀ n : ι → ℤ, a' (fun i => (n i : ℝ)) = 1) {γ : (κ → ℝ) → X}
    {Λ : (κ → ℝ) → τ.SplittingClass a} (hΛ : IsSplittingField γ univ Λ) {c : X' → κ → ℝ}
    (hc : IsEmbedding c) (hG : ∀ (d : Δ) x, c (d • x) = c x) {s : Set (κ → ℝ)}
    (hsr : s ⊆ range c) (hgc : ∀ x, c x ∈ s → g x = γ (c x)) (e : (κ → ℝ) ≃ₜ (κ → ℝ))
    (he : e '' s = Icc (-1) 1) {x : X'} (hx : c x ∈ s) :
    ∃ (γ' : (κ → ℝ) → X') (Λ' : (κ → ℝ) → τ'.SplittingClass a'),
      (∀ r ∈ Icc (-1 : κ → ℝ) 1, e (c (γ' r)) = r) ∧
      IsSplittingField γ' (Icc (-1) 1) Λ' ∧
      ∀ y, c y ∈ s → SplittingClass.push hb ha (Λ' (e (c y))) = Λ (c y) := by
  have hc' : IsEmbedding (e ∘ c) := e.isEmbedding.comp hc
  have : Nonempty X' := ⟨x⟩
  let γ' : (κ → ℝ) → X' := invFun (e ∘ c)
  have hr : Icc (-1 : κ → ℝ) 1 ⊆ range (e ∘ c) := by
    rw [← he, range_comp]
    exact image_mono hsr
  have hγ' : ∀ r ∈ Icc (-1 : κ → ℝ) 1, (e ∘ c) (γ' r) = r := fun r hr' => invFun_eq (hr hr')
  have hγc : ContinuousOn γ' (Icc (-1 : κ → ℝ) 1) :=
    hc'.isInducing.continuousOn_iff.2 (continuousOn_id.congr hγ')
  have hfix : ∀ (y : X') (v : ι → ℝ), a' v • y = y := fun y v => hc.injective (hG _ _)
  have hmem : ∀ {y : X'}, c y ∈ s → e (c y) ∈ Icc (-1 : κ → ℝ) 1 :=
    fun hy => he ▸ mem_image_of_mem e hy
  obtain ⟨C', hC', hpush⟩ := exists_push_eq hb ha (hfix x)
    (C := Λ (c x)) ((hΛ.point_eq _ trivial).trans (hgc x hx).symm)
  obtain ⟨Λ', hΛ', hΛx⟩ := exists_isSplittingField_Icc hacont hadd hint hγc
    (fun r _ => hfix _) (hmem hx) (hC'.trans (leftInverse_invFun hc'.injective x).symm)
  refine ⟨γ', Λ', hγ', hΛ', fun y hy => ?_⟩
  have hfield : IsSplittingField (fun r => g (γ' r)) (Icc (-1 : κ → ℝ) 1)
      fun r => Λ (e.symm r) := by
    have h := hΛ.comp (s' := Icc (-1 : κ → ℝ) 1) e.symm.continuous.continuousOn (mapsTo_univ _ _)
    refine ⟨fun r hr' => (h.point_eq r hr').trans ?_, h.exists_family⟩
    have hcr : c (γ' r) = e.symm r := e.injective ((hγ' r hr').trans (e.apply_symm_apply r).symm)
    obtain ⟨z, hz, rfl⟩ := he.ge hr'
    rw [e.symm_apply_apply] at hcr ⊢
    rw [hgc _ (by rw [hcr]; exact hz), hcr]
  have h0 : SplittingClass.push hb ha (Λ' (e (c x))) = Λ (e.symm (e (c x))) := by
    rw [hΛx, hpush, e.symm_apply_apply]
  exact ((hΛ'.push hb ha).eqOn (convex_Icc _ _).isPreconnected hfield (hmem hx) h0 (hmem hy)).trans
    (congrArg Λ (e.symm_apply_apply _))

omit [Fintype ι] [IsTopologicalGroup Δ] [T2Space Δ] [T2Space X'] [LocallyCompactSpace X'] in
/-- A group mapped injectively onto the image of the torus has its coordinates. -/
theorem exists_bodyCoordinates [T2Space G] (hacont : Continuous a)
    (ha_add : ∀ y y', a (y + y') = a y * a y') (ha_int : ∀ n : ι → ℤ, a (fun i => (n i : ℝ)) = 1)
    (hinc : Continuous inc) (hinj : Injective inc) (hrangeinc : range inc = range a) :
    ∃ a' : (ι → ℝ) → Δ, (∀ y, inc (a' y) = a y) ∧ Continuous a' ∧
      (∀ y y', a' (y + y') = a' y * a' y') ∧ (∀ n : ι → ℤ, a' (fun i => (n i : ℝ)) = 1) ∧
      Surjective a' := by
  choose a' ha using fun y => (hrangeinc.ge (mem_range_self y) : a y ∈ range inc)
  refine ⟨a', ha, ((hinc.isClosedEmbedding hinj).isInducing.continuous_iff).2
      (hacont.congr fun y => (ha y).symm), fun y y' => hinj (by rw [map_mul, ha, ha, ha, ha_add]),
    fun n => hinj (by rw [map_one, ha, ha_int]), fun d => ?_⟩
  obtain ⟨y, hy⟩ := hrangeinc.le (mem_range_self d)
  exact ⟨y, hinj (by rw [ha, hy])⟩

/-- Weights along a box, for parts equal to the boxes. -/
theorem IsSplittingField.hasPointWeights_of_eq_box [DecidableEq κ] {c : X' → κ → ℝ}
    {hG : ∀ (d : Δ) x, c (d • x) = c x} (hc : IsEmbedding c) {a₀ b₀ : κ → ℝ}
    (hrange : Icc a₀ b₀ ⊆ range c) (hsurj : Surjective a') (hinj : Injective inc)
    (hinc : Continuous inc) {γ : (κ → ℝ) → X'} (hγ : ∀ p ∈ Icc a₀ b₀, c (γ p) = p)
    {Λ' : (κ → ℝ) → τ'.SplittingClass a'} (hΛ' : IsSplittingField γ (Icc a₀ b₀) Λ')
    (hj : j = 2 * m) {p p' : κ → ℝ} (hp : p ∈ Icc a₀ b₀) (hp' : p' ∈ Icc a₀ b₀)
    {A T T' : SubMulAction Δ X'} (hA : A = boxSet hG a₀ b₀) (hT : T = boxSet hG p p)
    (hT' : T' = boxSet hG p' p') [Subsingleton T] [Subsingleton T']
    (hsub : MapsTo id (T : Set X') A) (hpr : IsProperMap (hsub.restrict id (T : Set X') A))
    (hsub' : MapsTo id (T' : Set X') A) (hpr' : IsProperMap (hsub'.restrict id (T' : Set X') A))
    (u : τ'.PartK A j) (q : τ'.frames T) (q' : τ'.frames T') {w : (ι → ℤ) →₀ ℤ}
    {C C' : τ.SplittingClass a} (hC : SplittingClass.push hb ha (Λ' p) = C)
    (hC' : SplittingClass.push hb ha (Λ' p') = C')
    {y₀ : τ'.PartK T j} (hy₀ : τ'.isBundleMap_id.pullK hsub hpr j u = y₀)
    (hw : HasPointWeights a C inc (fun e => F e.1) q ((τ'.restrict T).pointEquiv q hj y₀).1 w) :
    HasPointWeights a C' inc (fun e => F e.1) q'
      ((τ'.restrict T').pointEquiv q' hj (τ'.isBundleMap_id.pullK hsub' hpr' j u)).1 w := by
  subst hy₀ hT' hT hA
  exact hΛ'.hasPointWeights_of_box hb ha hc hrange hsurj hinj hinc hγ hj u hp hp' q q' hC hC' hw

include hb in
/-- **Along a compact convex body the restrictions of one class have the same weights** for a
field of the target. -/
theorem IsSplittingField.hasPointWeights_of_convex [IsTopologicalGroup G] [T2Space G]
    (hacont : Continuous a) (ha_add : ∀ y y', a (y + y') = a y * a y')
    (ha_int : ∀ m : ι → ℤ, a (fun i => (m i : ℝ)) = 1) (hinc : Continuous inc)
    (hinj : Injective inc) (hrangeinc : range inc = range a) {γ : (κ → ℝ) → X}
    {Λ : (κ → ℝ) → τ.SplittingClass a} (hΛ : IsSplittingField γ univ Λ) {c : X' → κ → ℝ}
    (hc : IsEmbedding c) (hG : ∀ (d : Δ) x, c (d • x) = c x) {s : Set (κ → ℝ)}
    (hs : Convex ℝ s) (hsc : IsCompact s) (hsi : (interior s).Nonempty) (hsr : s ⊆ range c)
    (hgc : ∀ x, c x ∈ s → g x = γ (c x)) {A T T' : SubMulAction Δ X'}
    (hA : (A : Set X') = c ⁻¹' s) [Subsingleton T] [Subsingleton T'] {x x' : X'}
    (hT : (T : Set X') = {x}) (hT' : (T' : Set X') = {x'}) (hsub : MapsTo id (T : Set X') A)
    (hp : IsProperMap (hsub.restrict id (T : Set X') A)) (hsub' : MapsTo id (T' : Set X') A)
    (hp' : IsProperMap (hsub'.restrict id (T' : Set X') A)) (hj : j = 2 * m)
    (u : τ'.PartK A j) (q : τ'.frames T) (q' : τ'.frames T') {w : (ι → ℤ) →₀ ℤ}
    {y₀ : τ'.PartK T j} (hy₀ : τ'.isBundleMap_id.pullK hsub hp j u = y₀)
    (hw : HasPointWeights a (Λ (c x)) inc (fun e => F e.1) q
      ((τ'.restrict T).pointEquiv q hj y₀).1 w) :
    HasPointWeights a (Λ (c x')) inc (fun e => F e.1) q'
      ((τ'.restrict T').pointEquiv q' hj (τ'.isBundleMap_id.pullK hsub' hp' j u)).1 w := by
  classical
  refine Exists.elim (exists_homeomorph_image_eq_Icc hs hsc hsi) fun e he => ?_
  refine Exists.elim (exists_bodyCoordinates hacont ha_add ha_int hinc hinj hrangeinc) fun a' ha' => ?_
  have hG' : ∀ (d : Δ) y, (e ∘ c) (d • y) = (e ∘ c) y := fun d y => congrArg e (hG d y)
  have hr : Icc (-1 : κ → ℝ) 1 ⊆ range (e ∘ c) := by
    rw [← he, range_comp]
    exact image_mono hsr
  have hxs : c x ∈ s := (hA ▸ hsub (hT ▸ mem_singleton x) : x ∈ c ⁻¹' s)
  have hxs' : c x' ∈ s := (hA ▸ hsub' (hT' ▸ mem_singleton x') : x' ∈ c ⁻¹' s)
  refine Exists.elim (hΛ.exists_push_eq_of_homeomorph hb ha'.1 ha'.2.1 ha'.2.2.1 ha'.2.2.2.1 hc hG
    hsr hgc e he hxs) fun γ' h => Exists.elim h fun Λ' h' => ?_
  have hA' : A = boxSet hG' (-1) 1 := SetLike.coe_injective <| hA.trans <| by
    show c ⁻¹' s = e ∘ c ⁻¹' Icc (-1) 1
    rw [preimage_comp, ← he, preimage_image_eq _ e.injective]
  have hpt : ∀ (y : X') (S : SubMulAction Δ X'), (S : Set X') = {y} →
      S = boxSet hG' (e (c y)) (e (c y)) := fun y S hS => SetLike.coe_injective <| hS.trans <| by
    show {y} = e ∘ c ⁻¹' Icc (e (c y)) (e (c y))
    rw [Icc_self, preimage_comp]
    ext z
    simp [hc.injective.eq_iff]
  exact h'.2.1.hasPointWeights_of_eq_box hb ha'.1 (hG := hG') (e.isEmbedding.comp hc) hr
    ha'.2.2.2.2 hinj hinc h'.1 hj (he ▸ mem_image_of_mem e hxs) (he ▸ mem_image_of_mem e hxs')
    hA' (hpt x T hT) (hpt x' T' hT') hsub hp hsub' hp' u q q' (h'.2.2 x hxs) (h'.2.2 x' hxs') hy₀ hw

end KTheory.CompactOperatorBundle
