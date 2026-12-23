/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Change
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Points
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Sides
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Shift

/-!
# Regions at both ends of a shift

A region is embedded into the beginning of a shift, and another region fills its end.  The first one
is a part of the second one if the paths to the base point are carried along the shift.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.widen`: the region with a larger graph.
* `FurtherTheorems.GraphHQFT.Region.carry`: the region with paths that are carried along a shift.
* `FurtherTheorems.GraphHQFT.Region.Embedding`: a region in a set of a cobordism.
* `FurtherTheorems.GraphHQFT.Region.Embedding.part`: at the beginning of a shift it is a part of the
  region at the end.

## Main results

* `FurtherTheorems.GraphHQFT.Region.sum_widen`: the state sum does not see a larger graph.
* `FurtherTheorems.GraphHQFT.Region.isSideDegree_widen`: neither do the degrees of sides.
* `FurtherTheorems.GraphHQFT.Region.sum_carry`: the state sum does not see carried paths if the
  vertices do not move.
* `FurtherTheorems.GraphHQFT.Region.Embedding.isRegular_wide`, `sum_wide`: points that are carried to
  the graph can be added to the graph.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface AlgebraicTopology
open FieldTheoryResults.CutOpen (Clear before after)
open scoped Manifold unitInterval

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]

/-- A path there and back, followed by another path. -/
theorem homotopic_trans_symm_trans {a b c a' b' : X} {p : Path a b} {p' : Path a' b'}
    (hp : ∀ t, p t = p' t) {r : Path a c} {r' : Path a' c} (hr : ∀ t, r t = r' t) {q : Path b c}
    (hq : ∀ t, q t = (p'.symm.trans r') t) : r.Homotopic (p.trans q) := by
  obtain rfl : a = a' := by simpa using hp 0
  obtain rfl : b = b' := by simpa using hp 1
  obtain rfl : p = p' := Path.ext (funext hp)
  obtain rfl : r = r' := Path.ext (funext hr)
  obtain rfl : q = p.symm.trans r := Path.ext (funext hq)
  exact (Path.Homotopic.refl_trans r).symm.trans ((Path.Homotopic.hcomp
    (Path.Homotopic.trans_symm p).symm (.refl r)).trans (Path.Homotopic.trans_assoc ..))

/-- A contractible path, run back before another path. -/
theorem homotopic_symm_trans_of_refl {Y : Type*} [TopologicalSpace Y] (f : C(Y, X)) {a b : Y}
    {p : Path a b} (h : ∃ e, (p.cast rfl e).Homotopic (.refl a)) {a' c : X} {r : Path (f a) c}
    {r' q : Path a' c} (hr : ∀ t, r' t = r t)
    (hq : ∀ t, q t = ((p.map f.continuous).symm.trans r) t) : q.Homotopic r' := by
  obtain ⟨rfl, h⟩ := h
  obtain rfl : a' = f a := by simpa using hr 0
  obtain rfl : r' = r := Path.ext (funext hr)
  obtain rfl : q = (p.map f.continuous).symm.trans r' := Path.ext (funext hq)
  exact (Path.Homotopic.hcomp ⟨(h.map f).some.symm₂⟩ (.refl r')).trans
    (Path.Homotopic.refl_trans r')

namespace Region

/-- The region with a larger graph. -/
def widen (P : Region X x) {S : Set P.around.W} (h : P.graph ⊆ S) : Region X x :=
  P.withMap S (P.map.comp ⟨fun q => ⟨q.1, fun hq => q.2 (h hq)⟩, by fun_prop⟩) fun q =>
    P.path ⟨q.1, fun hq => q.2 (h hq)⟩

variable {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k] {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ} [Nonempty R.Label]

/-- **The state sum does not see a larger graph.** -/
theorem sum_widen {P : Region X x} (hP : P.IsRegular) (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {S : Set P.around.W} (h : P.graph ⊆ S)
    (hS : S ∩ P.carrier ⊆ P.rim) (hv : ∀ i l, P.face i (stdSimplex.vertex l) ∉ S)
    {Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k} (hΨ : P.IsWeight R Ψ) :
    (P.widen h).sum φ R Ψ = P.sum φ R Ψ := by
  let K : ((P.widen h).map.comp offInclusion).Homotopy (P.map.comp (offMap (Q := P.widen h)
      (f := id) continuousOn_id fun _ _ hq hq' => hq (h hq'))) := .refl _
  exact (sum_withMap hP hγ hc hS h K (fun _ _ _ _ => (Path.Homotopic.refl_trans _).symm) hv
    hΨ).symm

/-- A system in a region is one for a larger graph. -/
def System.widen {P : Region X x} (T : P.System φ) {S : Set P.around.W} (h : P.graph ⊆ S) :
    (P.widen h).System φ :=
  { T with
    degree_free := fun p =>
      let i : C((P.widen h).free T.place, P.free T.place) :=
        ⟨fun q => ⟨q.1, fun hq => q.2 (h hq)⟩, by fun_prop⟩
      T.degree_free (p.map i.continuous) }

/-- **The degrees of sides do not see a larger graph.** -/
theorem isSideDegree_widen {P : Region X x} (hP : P.IsRegular) {S : Set P.around.W}
    (h : P.graph ⊆ S) (hS : (P.widen h).IsRegular) {i : P.Index} {m : Fin 3} {a : G}
    (ha : P.IsSideDegree φ i m a) : (P.widen h).IsSideDegree φ i m a := by
  obtain ⟨b, hb⟩ := hS.exists_isSideDegree φ i m
  obtain ⟨T, -⟩ := hP.exists_system φ
  obtain ⟨z, hz⟩ := T.range_place.ge (hP.isProper.face_mem i (sideMiddlePoint m))
  rwa [← ha T z hz, show colourDeg T.degree T.system z = b from hb (T.widen h) z hz]

section Carry

variable {E : Region X x} {S K Y : Set E.around.W} (s : Shift E.around S K Y E.carrier)
  {f : C(↥Sᶜ, X)} (hE : ∀ (w : ↥E.graphᶜ) (w' : ↥Sᶜ), (w' : E.around.W) = w → E.map w = f w')
  (κ : ∀ w, Path (f w) x)

open scoped Classical in
/-- **The region with paths to the base point that are carried along a shift.** -/
def carry : Region X x :=
  E.withMap E.graph E.map fun w =>
    if h : ∃ y : Clear s.map S, (s.map y.1 : E.around.W) = w then
      (((s.homotopy.evalAt h.choose).map f.continuous).symm.trans
        (κ (before s.map S h.choose))).cast (hE w (after s.map S h.choose) h.choose_spec) rfl
    else E.path w

variable {s κ}

/-- The paths that are carried along a shift. -/
theorem carry_path (y : Clear s.map S) (w : ↥E.graphᶜ) (h : (s.map y.1 : E.around.W) = w) (t : I) :
    (E.carry s hE κ).path w t =
      ((s.homotopy.evalAt y).map f.continuous).symm.trans (κ (before s.map S y)) t := by
  have h' : ∃ y : Clear s.map S, (s.map y.1 : E.around.W) = w := ⟨y, h⟩
  have e : h'.choose = y :=
    Subtype.ext (s.map.injective (Subtype.ext (h'.choose_spec.trans h.symm)))
  refine (congrArg (fun p : Path (E.map w) x => p t) (dif_pos h')).trans ?_
  rw [Path.cast_coe, e]

/-- **The state sum does not see carried paths** if the vertices of the triangles do not move. -/
theorem sum_carry (h : E.IsRegular) (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (hS : S ⊆ E.graph)
    (hK : ∀ i l, E.face i (stdSimplex.vertex l) ∈ Y ∩ K)
    (hκ : ∀ (w : ↥E.graphᶜ) (w' : ↥Sᶜ), (w' : E.around.W) = w → ∀ t, E.path w t = κ w' t)
    {Ψ : (E.around.W → R.Label) → (E.around.W → ℕ) → k} (hΨ : E.IsWeight R Ψ) :
    (E.carry s hE κ).sum φ R Ψ = E.sum φ R Ψ := by
  refine (sum_withMap (S := E.graph) (g := E.map) (η := (E.carry s hE κ).path) h hγ hc
    h.graph_inter_subset subset_rfl (.refl _) (fun q i l e => ?_) h.vertex_notMem hΨ).symm
  obtain ⟨hY, hK⟩ := hK i l
  rw [← e] at hY hK
  have hq : (s.map ⟨q.1, hY⟩ : E.around.W) = q.1 := s.map_eq ⟨q.1, hY⟩ hK
  let y : Clear s.map S := ⟨⟨q.1, hY⟩, fun hq => q.2.2 (hS hq), fun h => q.2.2 (hS (hq ▸ h))⟩
  exact (homotopic_symm_trans_of_refl f (s.homotopic_refl y hK) (hκ _ _ rfl)
    (carry_path hE y _ hq)).trans (Path.Homotopic.refl_trans _).symm

end Carry

/-- **A region in a set of a cobordism**: it is embedded with its orientation.  Its map and its
paths to the base point are given off a graph. -/
structure Embedding (P : Region X x) {W : HQFT.Cobordism.{0} 2} {S : Set W.W} (Y : Set W.W)
    {f : C(↥Sᶜ, X)} (κ : ∀ w, Path (f w) x) where
  /-- The embedding. -/
  map : C(P.around.W, W.W)
  injOn : InjOn map P.carrier
  mapsTo : MapsTo map P.carrier Y
  isInteriorPoint : ∀ q ∈ P.carrier \ P.rim, (𝓡∂ (2 + 1)).IsInteriorPoint (map q)
  isLocalCycleAt : ∀ q ∈ P.carrier \ P.rim, ∀ c,
    Manifold.IsLocalCycleAt P.around.orientation.toOrientation c q →
      Manifold.IsLocalCycleAt W.orientation.toOrientation (singularChainPush 3 map c) (map q)
  notMem : ∀ q ∈ P.carrier, q ∉ P.graph → map q ∉ S
  path_eq : ∀ (q : ↥P.graphᶜ) (w : ↥Sᶜ), (q : P.around.W) ∈ P.carrier → (w : W.W) = map q →
    ∀ t, κ w t = P.path q t

namespace Embedding

variable {E P P' : Region X x} {S K Y : Set E.around.W} {f : C(↥Sᶜ, X)} {κ : ∀ w, Path (f w) x}
  (i : P.Embedding Y κ) (i' : P'.Embedding Y κ) (s : Shift E.around S K Y E.carrier)

/-- The region whose graph contains the points that are carried to the graph. -/
def wide : Region X x :=
  P.widen (S := P.graph ∪ s.follow i.map ⁻¹' E.graph) subset_union_left

theorem follow_eq {q : P.around.W} (hq : q ∈ P.carrier) :
    s.follow i.map q = s.map ⟨i.map q, i.mapsTo hq⟩ :=
  s.follow_of_mem _

variable {s}

theorem eq_of_follow_eq {q : P.around.W} (hq : q ∈ P.carrier) {q' : P'.around.W}
    (hq' : q' ∈ P'.carrier) (h : s.follow i.map q = s.follow i'.map q') : i.map q = i'.map q' := by
  rw [i.follow_eq s hq, i'.follow_eq s hq'] at h
  exact congrArg Subtype.val (s.map.injective (Subtype.ext h))

section Part

variable (s) (hS : S ⊆ E.graph)
  (hE : ∀ (w : ↥E.graphᶜ) (w' : ↥Sᶜ), (w' : E.around.W) = w → E.map w = f w')
  {φ : FundamentalGroup.Concat X x ≃* G}

include hS in
/-- **A region in the beginning of a shift is a part of the region at its end.** -/
@[simps! map]
def part : (i.wide s).Part (E.carry s hE κ) φ := by
  have hc : ContinuousOn (s.follow i.map) P.carrier := continuousOn_iff_continuous_domRestrict.2 (by
    have : P.carrier.domRestrict (s.follow i.map) =
        fun q : P.carrier => (s.map ⟨i.map q, i.mapsTo q.2⟩ : E.around.W) :=
      funext fun q => i.follow_eq s q.2
    rw [this]
    exact continuous_subtype_val.comp (s.map.continuous.comp (by fun_prop)))
  have hm : MapsTo (s.follow i.map) P.carrier E.carrier := fun q hq => by
    rw [i.follow_eq s hq]
    exact (s.map _).2
  have hl : ∀ q : P.carrier, (q : P.around.W) ∉ P.rim → ∀ c : singularChain P.carrier 3,
      Manifold.IsLocalCycleAt P.around.orientation.toOrientation
          (singularChainPush 3 ⟨Subtype.val, continuous_subtype_val⟩ c) q →
        Manifold.IsLocalCycleAt E.around.orientation.toOrientation (singularChainPush 3
          ⟨P.carrier.domRestrict (s.follow i.map), hc.domRestrict⟩ c) (s.follow i.map q) :=
    fun q hq c h => by
      let i₁ : C(P.carrier, Y) := ⟨fun q => ⟨i.map q, i.mapsTo q.2⟩, by fun_prop⟩
      have h₁ := i.isLocalCycleAt q ⟨q.2, hq⟩ _ h
      rw [← singularChainPush_comp] at h₁
      have h₂ := s.isLocalCycleAt ⟨i.map q, i.mapsTo q.2⟩ (i.isInteriorPoint q ⟨q.2, hq⟩)
        (singularChainPush 3 i₁ c) (by rwa [← singularChainPush_comp])
      rw [← singularChainPush_comp] at h₂
      rw [i.follow_eq s q.2]
      convert h₂ using 3
      exact ContinuousMap.ext fun q => i.follow_eq s q.2
  have hg : ∀ q ∈ P.carrier, q ∉ (i.wide s).graph → s.follow i.map q ∉ E.graph := fun q _ h h' =>
    h (.inr h')
  let i₀ : C((i.wide s).Off, Clear s.map S) := ⟨fun q => ⟨⟨i.map q.1, i.mapsTo q.2.1⟩,
    i.notMem _ q.2.1 fun h => q.2.2 (.inl h), fun h =>
      hg _ q.2.1 q.2.2 (i.follow_eq s q.2.1 ▸ hS h)⟩, by fun_prop⟩
  have hκ : ∀ (q : (i.wide s).Off) t,
      κ (before s.map S (i₀ q)) t = (i.wide s).path (offInclusion q) t :=
    fun q => i.path_eq ⟨q.1, fun h => q.2.2 (.inl h)⟩ _ q.2.1 rfl
  let H : ((i.wide s).map.comp offInclusion).Homotopy
      (E.map.comp (offMap (Q := i.wide s) hc hg)) :=
    { toFun := fun z => f (s.homotopy (z.1, i₀ z.2))
      continuous_toFun := by fun_prop
      map_zero_left := fun q => by
        rw [s.homotopy.apply_zero]
        exact (κ _).source.symm.trans ((hκ q 0).trans ((i.wide s).path _).source)
      map_one_left := fun q => by
        rw [s.homotopy.apply_one]
        exact (hE _ _ (i.follow_eq s q.2.1).symm).symm }
  exact .ofHomotopy (s.follow i.map) hc (fun q hq q' hq' e =>
    i.injOn hq hq' (i.eq_of_follow_eq i hq hq' e)) hm hl hg H fun q _ _ _ =>
      homotopic_trans_symm_trans (p := H.evalAt q)
        (p' := (s.homotopy.evalAt (i₀ q)).map f.continuous) (fun t => rfl) (fun t => (hκ q t).symm)
          (carry_path hE (i₀ q) _ (i.follow_eq s q.2.1).symm)

end Part

section Wide

variable (hP : P.IsRegular) (hP' : P'.IsRegular) (hE : E.IsRegular) {N : Type} {n : N → P.Index}
  {n' : N → P'.Index} (hn : ∀ c q, i.map (P.face (n c) q) = i'.map (P'.face (n' c) q))
  (hN : ∀ q ∈ P.carrier, ∀ q' ∈ P'.carrier, i.map q = i'.map q' → ∃ c p, P.face (n c) p = q)
  (hf : ∀ j, (∃ m, ∀ q, E.face j q = s.follow i.map (P.face m q)) ∨
    ∃ m, ∀ q, E.face j q = s.follow i'.map (P'.face m q))

include hP hP' hE hn hN hf

/-- Points that are carried to the graph are on triangles, but not their vertices. -/
theorem exists_face_eq {q : P.around.W} (hq : q ∈ P.carrier) (h : s.follow i.map q ∈ E.graph) :
    ∃ m p, P.face m p = q ∧ ∀ l, p ≠ stdSimplex.vertex l := by
  obtain ⟨j, p, hj⟩ := mem_iUnion.1 (hE.graph_inter_subset ⟨h, i.follow_eq s hq ▸ (s.map _).2⟩)
  have hp : ∀ l, p ≠ stdSimplex.vertex l := by
    rintro l rfl
    exact hE.vertex_notMem j l (hj ▸ h)
  obtain ⟨m, hm⟩ | ⟨m, hm⟩ := hf j
  · have := hP.isProper.face_mem m p
    exact ⟨m, p, i.injOn this hq (i.eq_of_follow_eq i this hq ((hm p).symm.trans hj)), hp⟩
  · have hm' := hP'.isProper.face_mem m p
    have e := i'.eq_of_follow_eq i hm' hq ((hm p).symm.trans hj)
    obtain ⟨c, p', rfl⟩ := hN q hq _ hm' e.symm
    refine ⟨n c, p', rfl, ?_⟩
    rintro l rfl
    obtain ⟨ρ, h⟩ := hP'.exists_perm
      (i'.injOn hm' (hP'.isProper.face_mem (n' c) _) (e.trans (hn c _)))
    exact hp _ (eq_vertex_of_perm h rfl)

theorem wide_subset : (P.graph ∪ s.follow i.map ⁻¹' E.graph) ∩ P.carrier ⊆ P.rim := by
  rintro q ⟨h | h, hq⟩
  · exact hP.graph_inter_subset ⟨h, hq⟩
  · obtain ⟨m, p, rfl, -⟩ := i.exists_face_eq i' hP hP' hE hn hN hf hq h
    exact mem_iUnion.2 ⟨m, mem_range_self p⟩

theorem vertex_notMem_wide (m : P.Index) (l : Fin 3) :
    P.face m (stdSimplex.vertex l) ∉ P.graph ∪ s.follow i.map ⁻¹' E.graph := by
  rintro (h | h)
  · exact hP.vertex_notMem m l h
  · obtain ⟨m', p, e, hp⟩ := i.exists_face_eq i' hP hP' hE hn hN hf (hP.isProper.face_mem m _) h
    obtain ⟨ρ, h⟩ := hP.exists_perm e
    exact hp _ (eq_vertex_of_perm h rfl)

/-- The region with the larger graph is regular. -/
theorem isRegular_wide : (i.wide s).IsRegular :=
  hP.withMap (i.wide_subset i' hP hP' hE hn hN hf) (i.vertex_notMem_wide i' hP hP' hE hn hN hf)

variable {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k] {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ} [Nonempty R.Label]

/-- The region with the larger graph has the same state sum. -/
theorem sum_wide (hγ : γ.IsGFusion k) (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    {Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k} (hΨ : P.IsWeight R Ψ) :
    (i.wide s).sum φ R Ψ = P.sum φ R Ψ :=
  sum_widen hP hγ hc _ (i.wide_subset i' hP hP' hE hn hN hf)
    (i.vertex_notMem_wide i' hP hP' hE hn hN hf) hΨ

end Wide

end Embedding

end Region

end FurtherTheorems.GraphHQFT

end
