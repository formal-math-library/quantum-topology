/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Union
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Union.Iso

/-!
# Graphs between surfaces on some components

A graph between surfaces lies on some components of the manifold of another one.  If these are all,
the matrices are equal, and two complementary parts give a Kronecker product.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutBordism.Restriction`: graphs between surfaces on some components of
  another one.

## Main results

* `FurtherTheorems.GraphHQFT.CutBordism.Restriction.matOf_eq`: the matrices of isomorphic graphs.
* `FurtherTheorems.GraphHQFT.CutBordism.matOf_union`: the matrix of a disjoint union.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison
open scoped Manifold Kronecker

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]

section

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G}
  {M M' L L' : LabelledSurface S φ}

theorem markColour_eq {i : M.M → L.M} {i' : M'.M → L'.M} (H : M.IsPart L i)
    (H' : M'.IsPart L' i') {a : Marks M M'} {b : Marks L L'}
    (hb : markTile b (1 / 2, 0) = (markTile a (1 / 2, 0)).map i i') :
    markColour a = markColour b := by
  rcases a with a | a <;> rcases b with b | b
  · rw [H.eq_mark (Sum.inl_injective hb)]
    exact (H.colour_mark a).symm
  · exact (Sum.inr_ne_inl hb).elim
  · exact (Sum.inl_ne_inr hb).elim
  · rw [H'.eq_mark (Sum.inr_injective hb)]
    exact (H'.colour_mark a).symm

namespace CutBordism

/-- **A graph between surfaces on some components** of the manifold of another one, with the parts
`i` and `i'` of its surfaces, the same tracks and isomorphisms of the colours that agree with those
at the marked points. -/
structure Restriction (P : CutBordism M M') (Q : CutBordism L L') (i : M.M → L.M)
    (i' : M'.M → L'.M) extends P.toColouredCutGraph.Restriction Q.toColouredCutGraph where
  place_inl : ∀ m, toRestriction.place (P.place (.inl m)) = Q.place (.inl (i m))
  place_inr : ∀ m, toRestriction.place (P.place (.inr m)) = Q.place (.inr (i' m))
  couponTrack_eq : ∀ c s,
    Q.colouring.couponTrack (part.coupon c) s = P.colouring.couponTrack c s
  strandTrack_eq : ∀ r s,
    Q.colouring.strandTrack (part.strand r) s = P.colouring.strandTrack r s
  iso_eq : ∀ r h h' (e : markColour (P.mark (⟨r.1.1, h⟩, r.1.2)) =
      markColour (Q.mark (⟨(part.strand r).1.1, h'⟩, (part.strand r).1.2))),
    colouringIso.iso r ≪≫ Q.colourIso (part.strand r) h' = P.colourIso r h ≪≫ eqToIso e

namespace Restriction

variable {P : CutBordism M M'} {Q : CutBordism L L'} {i : M.M → L.M} {i' : M'.M → L'.M}
  (E : P.Restriction Q i i')

theorem place_place (m : M.M ⊕ M'.M) : E.place (P.place m) = Q.place (m.map i i') := by
  rcases m with m | m
  exacts [E.place_inl m, E.place_inr m]

/-- The tile at the end of a cut strand. -/
theorem markTile_eq (r : P.graph.Strand) (h : r.1.1 ∈ P.graph.cut) (h') :
    markTile (Q.mark (⟨(E.part.strand r).1.1, h'⟩, (E.part.strand r).1.2)) (1 / 2, 0) =
      (markTile (P.mark (⟨r.1.1, h⟩, r.1.2)) (1 / 2, 0)).map i i' := by
  have hc := TiledSurface.centre_mem
  have hl : ((1 / 2 : ℝ), RibbonGraphB.level r.1.2, (0 : ℝ)) ∈ FieldTheoryResults.SurgeryHQFT.box :=
    ⟨by norm_num, FurtherTheory.GraphHQFT.RibbonGraph.level_mem _, by norm_num⟩
  have he : (E.part.strand r).1.2 = r.1.2 := by
    have := E.isRestriction.mem_cut _ h r.1.2
    rw [CutGraph.Part.strand, CutGraph.strand, dif_pos this]
  refine Q.injective_place ((Q.tile_eq _ _ hc).trans ?_)
  rw [← E.place_place, P.tile_eq _ _ hc]
  refine Eq.trans ?_ (E.isRestriction.thick_eq r hl)
  exact congrArg (fun e => Q.graph.thick (E.part.strand r) (1 / 2, RibbonGraphB.level e, 0)) he

end Restriction

end CutBordism

end

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]

section Frames

variable {S : BraidedGCrossed k G γ.GCentre} {φ : FundamentalGroup.Concat X x ≃* G}
  {M M' L L' : LabelledSurface S φ} {i : M.M → L.M} {i' : M'.M → L'.M} {f : Frame M R}
  {f' : Frame M' R} {F : Frame L R} {F' : Frame L' R}

variable {s : f.State} {s' : f'.State} {r : F.State} {r' : F'.State}

/-- The slit at a marked point of a part. -/
theorem markSlit_eq (h : f.graph s i ≤ F.graph r id) (h' : f'.graph s' i' ≤ F'.graph r' id)
    {a : Marks M M'} {b : Marks L L'}
    (hb : markTile b (1 / 2, 0) = (markTile a (1 / 2, 0)).map i i')
    (e : markColour a = markColour b) :
    markSlit s.2 s'.2 a = (markSlit r.2 r'.2 b).ofIso (eqToIso e) := by
  rcases a with a | a <;> rcases b with b | b
  exacts [SlitMap.eq_ofIso (Frame.slit_eq h (Sum.inl_injective hb)) e, (Sum.inr_ne_inl hb).elim,
    (Sum.inl_ne_inr hb).elim, SlitMap.eq_ofIso (Frame.slit_eq h' (Sum.inr_injective hb)) e]

/-- The paths of a frame of a part are those of a frame of the surface. -/
def PathsAgree (H : M.IsPart L i) (f : Frame M R) (F : Frame L R) : Prop :=
  ∀ (m : M.Off) h, (F.path ⟨i m.1, h⟩).Homotopic ((f.path m).cast (H.1 m h) rfl)

end Frames

namespace CutBordism

variable {hγ : γ.IsGFusion k} [IsIdempotentComplete C]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  {M M' L L' : LabelledSurface (Crossing.structure' hγ.anchor cr) φ} {P : CutBordism M M'}
  {Q : CutBordism L L'} {i : M.M → L.M} {i' : M'.M → L'.M} (E : P.Restriction Q i i')
  (H : M.IsPart L i) (H' : M'.IsPart L' i') {f : Frame M R} {f' : Frame M' R} {F : Frame L R}
  {F' : Frame L' R}

namespace Restriction

variable {s : f.State} {r : F.State} {s' : f'.State} {r' : F'.State}

include H H' in
theorem cutSlits_eq (h : f.graph s i ≤ F.graph r id) (h' : f'.graph s' i' ≤ F'.graph r' id) :
    E.cutSlits (Q.slits r.2 r'.2) = P.slits s.2 s'.2 := by
  funext l hl
  have ht := E.markTile_eq l hl (E.isRestriction.mem_cut_strand hl)
  have e := markColour_eq H H' ht
  have hs := markSlit_eq h h' ht e
  have he := E.iso_eq l hl _ e
  rw [slits, hs]
  have hc : ∀ {A A' A'' : γ.GCentre} (θ : A ≅ A') (θ' : A' ≅ A'') (m : SlitMap R A''),
      (m.ofIso θ').ofIso θ = m.ofIso (θ ≪≫ θ') := fun θ θ' m => by
    simp only [SlitMap.ofIso, Iso.trans_hom, Iso.trans_inv, Category.assoc]
    exact congrArg _ (Category.assoc _ _ _)
  exact (hc _ _ _).trans ((congrArg (SlitMap.ofIso · _) he).trans (hc _ _ _).symm)

theorem comp_inTri {t : f.Tri} {T : F.Tri} (h : ∀ q, F.tri T q = i (f.tri t q)) :
    E.place.comp (P.inTri f t) = Q.inTri F T :=
  ContinuousMap.ext fun q => (E.place_inl _).trans (congrArg (Q.place ∘ .inl) (h q).symm)

theorem comp_outTri {t : f'.Tri} {T : F'.Tri} (h : ∀ q, F'.tri T q = i' (f'.tri t q)) :
    E.place.comp (P.outTri f' t) = Q.outTri F' T :=
  ContinuousMap.ext fun q => (E.place_inr _).trans (congrArg (Q.place ∘ .inr) (h q).symm)

variable {H H'}

/-- **The choices on some components** that choices for the whole graph give. -/
def choice (D : Q.Choice F F') (h : PathsAgree H f F) (h' : PathsAgree H' f' F') (hi : Injective i)
    (hi' : Injective i') : P.Choice f f' :=
  have key : ∀ {q q' : ↥Q.graph.supportᶜ} (_ : q = q') {a : X} (e : a = Q.map q')
      {p : Path (Q.map q) x} {r : Path a x}, (D.path q).Homotopic p → (∀ s, p s = r s) →
        ((D.path q').cast e rfl).Homotopic r := by
    rintro q _ rfl _ rfl p r hp hr
    obtain rfl : p = r := Path.ext (funext hr)
    exact hp
  { split := E.colouringIso.splits D.split
    path := fun q => (D.path ⟨E.place q, E.place_notMem q.2⟩).cast (E.map_eq _ _ _).symm rfl
    path_inl := fun m hm => key (Subtype.ext (E.place_inl m).symm) _
      ((D.path_inl ⟨i m.1, H.notMem hi m⟩ (E.place_inl m ▸ E.place_notMem hm)).trans
        ((h m _).pathCast _ _)) fun _ => rfl
    path_inr := fun m hm => key (Subtype.ext (E.place_inr m).symm) _
      ((D.path_inr ⟨i' m.1, H'.notMem hi' m⟩ (E.place_inr m ▸ E.place_notMem hm)).trans
        ((h' m _).pathCast _ _)) fun _ => rfl
    path_corner := fun v => key (Subtype.ext (E.isRestriction.corner_eq v)) _ (D.path_corner _)
      (E.cornerPath_eq E.couponTrack_eq E.strandTrack_eq v) }

variable [Nonempty R.Label]

/-- **The matrices of isomorphic graphs** have the same entries. -/
theorem matOf_eq (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (h : Surjective E.place)
    (D : Q.Choice F F') (hf : PathsAgree H f F) (hf' : PathsAgree H' f' F') (hi : Injective i)
    (hi' : Injective i') (hr : F.graph r id = f.graph s i) (hr' : F'.graph r' id = f'.graph s' i') :
    Q.matOf D r' r = P.matOf (E.choice D hf hf' hi hi') s' s := by
  have hs := Frame.isCopy hr
  have hs' := Frame.isCopy hr'
  let _ := Fintype.ofFinite F.Tri
  let _ := Fintype.ofFinite f.Tri
  have hn : r.1.norm = s.1.norm := hs.norm_eq hi
  let D₀ := E.choice D hf hf' hi hi'
  let A := Q.region (Sum.elim (Q.inTri F) (Q.outTri F')) D.path
  let A₀ := P.region (Sum.elim (P.inTri f) (P.outTri f')) D₀.path
  let Φ := fun (χ : P.space.W → R.Label) (s₀ : P.space.W → ℕ) =>
    (A₀.frozen (.inr ∘ .inr) s'.1 χ s₀ * A₀.frozen (.inr ∘ .inl) s.1 χ s₀ : k)
  have key := E.value_eq h D.split (Q.slits r.2 r'.2) (f := Sum.elim (Q.inTri F) (Q.outTri F'))
    (f₁ := Sum.elim (P.inTri f) (P.outTri f')) (ζ := D.path) (η := D₀.path) (Φ := Φ) hc ?_ ?_
    (P.isRegular_region f f' _) (Q.isRegular_region F F' _) (fun _ _ _ _ => .refl _)
    ((A₀.isWeight_frozen _ _).frozen_mul _ _)
  · rw [E.cutSlits_eq H H' hr.ge hr'.ge] at key
    refine congrArg₂ (· * ·) hn (Eq.trans ?_ key)
    refine congrArg (Q.value _ _ _ _) (funext₂ fun χ s₀ => ?_)
    have h₁ : (A.frozen (.inr ∘ .inr) r'.1 χ s₀ : k) = _ :=
      hs'.frozen_eq (P := A) (P₀ := A₀) (ι := .inr ∘ .inr) (ι₀ := .inr ∘ .inr) (e := E.place)
        (fun _ _ h q => congrArg (· q) (E.comp_outTri h).symm) χ s₀
    have h₀ : (A.frozen (.inr ∘ .inl) r.1 χ s₀ : k) = _ :=
      hs.frozen_eq (P := A) (P₀ := A₀) (ι := .inr ∘ .inl) (ι₀ := .inr ∘ .inl) (e := E.place)
        (fun _ _ h q => congrArg (· q) (E.comp_inTri h).symm) χ s₀
    exact congrArg₂ (· * ·) h₁ h₀
  · rintro (t | t)
    · obtain ⟨T, hT, -⟩ := hs.1 t
      exact ⟨.inl T, (E.comp_inTri hT).symm⟩
    · obtain ⟨T, hT, -⟩ := hs'.1 t
      exact ⟨.inr T, (E.comp_outTri hT).symm⟩
  · rintro (T | T)
    · obtain ⟨t, ht, -⟩ := hs.2 T
      exact ⟨.inl t, E.comp_inTri ht⟩
    · obtain ⟨t, ht, -⟩ := hs'.2 T
      exact ⟨.inr t, E.comp_outTri ht⟩

end Restriction

section Union

variable {N N' : LabelledSurface (Crossing.structure' hγ.anchor cr) φ} {P' : CutBordism N N'}
  (D : M.DisjointUnion N L) (D' : M'.DisjointUnion N' L') (E : P.Restriction Q D.i D'.i)
  (E' : P'.Restriction Q D.j D'.j) {g : Frame N R} {g' : Frame N' R}

variable {D D'} [Nonempty R.Label] {s : f.State} {t : g.State} {r : F.State} {s' : f'.State}
  {t' : g'.State} {r' : F'.State}

/-- **The matrix of a disjoint union** has the products of entries as entries. -/
theorem matOf_eq_mul (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (h : IsCompl (range E.place) (range E'.place)) (c : Q.Choice F F')
    (hf : PathsAgree D.isPart_i f F) (hf' : PathsAgree D'.isPart_i f' F')
    (hg : PathsAgree D.isPart_j g F) (hg' : PathsAgree D'.isPart_j g' F')
    (hr : F.graph r id = f.graph s D.i ⊔ g.graph t D.j)
    (hr' : F'.graph r' id = f'.graph s' D'.i ⊔ g'.graph t' D'.j) : Q.matOf c r' r =
      P.matOf (E.choice c hf hf' D.injective_i D'.injective_i) s' s *
        P'.matOf (E'.choice c hg hg' D.injective_j D'.injective_j) t' t := by
  let _ := Fintype.ofFinite F.Tri
  let _ := Fintype.ofFinite f.Tri
  let _ := Fintype.ofFinite g.Tri
  have hs := Frame.isUnion hr
  have hs' := Frame.isUnion hr'
  have hn : r.1.norm = s.1.norm * t.1.norm :=
    hs.norm_eq D.injective_i D.injective_j D.isCompl_range.disjoint
  let c₀ := E.choice c hf hf' D.injective_i D'.injective_i
  let c₁ := E'.choice c hg hg' D.injective_j D'.injective_j
  let A := Q.region (Sum.elim (Q.inTri F) (Q.outTri F')) c.path
  let A₀ := P.region (Sum.elim (P.inTri f) (P.outTri f')) c₀.path
  let A₁ := P'.region (Sum.elim (P'.inTri g) (P'.outTri g')) c₁.path
  let Φ₀ := fun (χ : P.space.W → R.Label) (s₀ : P.space.W → ℕ) =>
    (A₀.frozen (.inr ∘ .inr) s'.1 χ s₀ * A₀.frozen (.inr ∘ .inl) s.1 χ s₀ : k)
  let Φ₁ := fun (χ : P'.space.W → R.Label) (s₀ : P'.space.W → ℕ) =>
    (A₁.frozen (.inr ∘ .inr) t'.1 χ s₀ * A₁.frozen (.inr ∘ .inl) t.1 χ s₀ : k)
  have key := ColouredCutGraph.Restriction.value_eq_mul E.toRestriction E'.toRestriction h
    c.split (Q.slits r.2 r'.2) hc (f := Sum.elim (Q.inTri F) (Q.outTri F'))
    (f₁ := Sum.elim (P.inTri f) (P.outTri f')) (f₂ := Sum.elim (P'.inTri g) (P'.outTri g'))
    (ζ := c.path) (η₁ := c₀.path) (η₂ := c₁.path) (Φ₁ := Φ₀) (Φ₂ := Φ₁) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_
  · rw [E.cutSlits_eq D.isPart_i D'.isPart_i (le_sup_left.trans hr.ge) (le_sup_left.trans hr'.ge),
      E'.cutSlits_eq D.isPart_j D'.isPart_j (le_sup_right.trans hr.ge)
        (le_sup_right.trans hr'.ge)] at key
    refine (congrArg₂ (· * ·) hn ?_).trans (mul_mul_mul_comm _ _ _ _)
    refine Eq.trans ?_ key
    refine congrArg (Q.value _ _ _ _) (funext₂ fun χ s₀ => ?_)
    have h₁ : (A.frozen (.inr ∘ .inr) r'.1 χ s₀ : k) = _ :=
      hs'.frozen_eq (P := A) (P₀ := A₀) (P₁ := A₁) (ι := .inr ∘ .inr) (ι₀ := .inr ∘ .inr)
        (ι₁ := .inr ∘ .inr) (e₀ := E.place) (e₁ := E'.place)
        (fun _ _ h q => congrArg (· q) (E.comp_outTri h).symm)
        (fun _ _ h q => congrArg (· q) (E'.comp_outTri h).symm) χ s₀
    have h₀ : (A.frozen (.inr ∘ .inl) r.1 χ s₀ : k) = _ :=
      hs.frozen_eq (P := A) (P₀ := A₀) (P₁ := A₁) (ι := .inr ∘ .inl) (ι₀ := .inr ∘ .inl)
        (ι₁ := .inr ∘ .inl) (e₀ := E.place) (e₁ := E'.place)
        (fun _ _ h q => congrArg (· q) (E.comp_inTri h).symm)
        (fun _ _ h q => congrArg (· q) (E'.comp_inTri h).symm) χ s₀
    exact (congrArg₂ (· * ·) h₁ h₀).trans (mul_mul_mul_comm _ _ _ _)
  · rintro (t₀ | t₀)
    · obtain ⟨T, hT, -⟩ := hs.exists_left t₀
      exact ⟨.inl T, (E.comp_inTri hT).symm⟩
    · obtain ⟨T, hT, -⟩ := hs'.exists_left t₀
      exact ⟨.inr T, (E.comp_outTri hT).symm⟩
  · rintro (t₀ | t₀)
    · obtain ⟨T, hT, -⟩ := hs.exists_right t₀
      exact ⟨.inl T, (E'.comp_inTri hT).symm⟩
    · obtain ⟨T, hT, -⟩ := hs'.exists_right t₀
      exact ⟨.inr T, (E'.comp_outTri hT).symm⟩
  · rintro (T | T)
    · exact (hs.match_or T).imp (fun ⟨t₀, h, _⟩ => ⟨.inl t₀, E.comp_inTri h⟩)
        fun ⟨t₀, h, _⟩ => ⟨.inl t₀, E'.comp_inTri h⟩
    · exact (hs'.match_or T).imp (fun ⟨t₀, h, _⟩ => ⟨.inr t₀, E.comp_outTri h⟩)
        fun ⟨t₀, h, _⟩ => ⟨.inr t₀, E'.comp_outTri h⟩
  · exact P.isRegular_region f f' _
  · exact P'.isRegular_region g g' _
  · exact Q.isRegular_region F F' _
  · exact fun _ _ _ _ => .refl _
  · exact fun _ _ _ _ => .refl _
  · exact (A₀.isWeight_frozen _ _).frozen_mul _ _
  · exact (A₁.isWeight_frozen _ _).frozen_mul _ _

variable (f f' g g') in
/-- **The matrix of a disjoint union** is the Kronecker product of the matrices of the parts. -/
theorem matOf_union (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (h : IsCompl (range E.place) (range E'.place))
    (c : Q.Choice (.union D f g) (.union D' f' g')) : ∃ c₀ c₁,
      (Q.matOf c).submatrix (Frame.unionState D' f' g').symm (Frame.unionState D f g).symm =
        P.matOf c₀ ⊗ₖ P'.matOf c₁ := by
  have hom : ∀ {a b : X} {p q : Path a b}, (∀ s, p s = q s) → p.Homotopic q := fun h => by
    rw [Path.ext (funext h)]
  have hf : PathsAgree D.isPart_i f (.union D f g) := fun _ _ =>
    hom fun s => Frame.union_path_i D f g rfl s
  have hg : PathsAgree D.isPart_j g (.union D f g) := fun _ _ =>
    hom fun s => Frame.union_path_j D f g rfl s
  have hf' : PathsAgree D'.isPart_i f' (.union D' f' g') := fun _ _ =>
    hom fun s => Frame.union_path_i D' f' g' rfl s
  have hg' : PathsAgree D'.isPart_j g' (.union D' f' g') := fun _ _ =>
    hom fun s => Frame.union_path_j D' f' g' rfl s
  refine ⟨E.choice c hf hf' D.injective_i D'.injective_i,
    E'.choice c hg hg' D.injective_j D'.injective_j, ?_⟩
  ext ⟨s', t'⟩ ⟨s, t⟩
  refine matOf_eq_mul E E' hc h c hf hf' hg hg' ?_ ?_ <;>
    exact (Frame.graph_union _ _ _ _ id).trans (by rw [Equiv.apply_symm_apply]; rfl)

end Union

end CutBordism

end FurtherTheorems.GraphHQFT

end
