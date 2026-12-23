/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Rename
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Union.Pattern
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Union.Weight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.Part

/-!
# Frames of disjoint unions

Two frames form one of the disjoint union, whose states are pairs.  Other orders of the surfaces
give the same frames with other names.

## Main definitions

* `FurtherTheorems.GraphHQFT.Frame.union`: the frame of a disjoint union made of two frames.
* `FurtherTheorems.GraphHQFT.Frame.unionState`: its states are the pairs of states.

## Main results

* `FurtherTheorems.GraphHQFT.Frame.isRenamed_swap`, `isRenamed_assoc`, `isRenamed_unit`: the order of
  the surfaces does not matter.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {S : BraidedGCrossed k G γ.GCentre} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N L : LabelledSurface S φ} (D : M.DisjointUnion N L) (f : Frame M R) (g : Frame N R)

namespace Frame

theorem exists_unionPath (q : L.Off) : ∃ p : Path (L.charMap.1 q) x,
    (∀ m : M.Off, q.1 = D.i m.1 → ∀ s, p s = f.path m s) ∧
      ∀ m : N.Off, q.1 = D.j m.1 → ∀ s, p s = g.path m s := by
  have hd : ∀ m n, D.i m ≠ D.j n := fun m n =>
    D.isCompl_range.disjoint.ne_of_mem (mem_range_self m) (mem_range_self n)
  rcases D.isCompl_range.codisjoint.top_le (mem_univ q.1) with h | h
  · obtain ⟨m, hm⟩ := D.isPart_i.exists_off h
    obtain ⟨_, hq⟩ := q
    subst hm
    refine ⟨(f.path m).cast (D.isPart_i.1 m hq) rfl, fun m' h' s => ?_,
      fun n h' => (hd _ _ h').elim⟩
    obtain rfl : m = m' := Subtype.ext (D.injective_i h')
    rfl
  · obtain ⟨m, hm⟩ := D.isPart_j.exists_off h
    obtain ⟨_, hq⟩ := q
    subst hm
    refine ⟨(g.path m).cast (D.isPart_j.1 m hq) rfl, fun n h' => (hd _ _ h'.symm).elim,
      fun m' h' s => ?_⟩
    obtain rfl : m = m' := Subtype.ext (D.injective_j h')
    rfl

variable {f} in
/-- The paths from the ends of the slit of a tile of a part. -/
theorem mk_eq_of_isPart {i : M.M → L.M} (H : M.IsPart L i) (hi : Injective i) {a : Fin M.marks}
    {b : Bool} {p : Path (L.charMap.1 (L.corner (H.mark a) b)) x}
    (hp : ∀ s, p s = f.path (M.corner a b) s) : .mk p =
      ((Path.Homotopic.Quotient.mk (L.cornerCurve (H.mark a) b)).map L.charMap.1).trans
        (TiledSurface.image (L.track (H.mark a)).2).symm := by
  have aux : ∀ {y y' z z' : X} (_ : y = y') (_ : z = z') {α : Path.Homotopic.Quotient y z}
      {α' : Path.Homotopic.Quotient y' z'} {β : Path.Homotopic.Quotient x z}
      {β' : Path.Homotopic.Quotient x z'}, α ≍ α' → β ≍ β' → α.trans β.symm ≍ α'.trans β'.symm := by
    rintro _ _ _ _ rfl rfl α α' β β' rfl rfl
    rfl
  have key : ∀ {q : ℝ × ℝ} (hq : q ∈ unitTile) h h', L.charMap.1 ⟨L.tile (H.mark a) q, h⟩ =
      M.charMap.1 ⟨M.tile a q, h'⟩ := fun hq h h' =>
    (congrArg L.charMap.1 (Subtype.ext (H.tile_mark a hq))).trans
      (H.1 ⟨_, h'⟩ (H.notMem hi ⟨_, h'⟩))
  have hc : TiledSurface.slitEnd b ∈ unitTile := ⟨(endBox_mem b).1, (endBox_mem b).2.2⟩
  refine eq_of_heq ((mk_heq hp).trans ((heq_of_eq (f.path_corner a b)).trans (aux ?_ ?_ ?_
    (H.image_track_heq hi a).symm)))
  · exact (key hc _ _).symm
  · exact (key ⟨by norm_num, by norm_num⟩ _ _).symm
  · exact mk_heq fun s => (key (TiledSurface.slitMix_mem b s) _ _).symm

/-- The summands of the colour of a marked point of one of two surfaces. -/
def sumSplit : ∀ a : Fin M.marks ⊕ Fin N.marks, ColourSplit R
    (a.elim (fun a => TiledSurface.degree φ (M.track a).2) fun a =>
      TiledSurface.degree φ (N.track a).2) (a.elim M.colour N.colour)
  | .inl a => f.split a
  | .inr a => g.split a

/-- **The frame of a disjoint union** made of two frames. -/
def union : Frame L R where
  Tri := f.Tri ⊕ g.Tri
  finite := inferInstance
  tri t := D.place.comp (Sum.elim (fun t => (⟨.inl, continuous_inl⟩ : C(_, _)).comp (f.tri t))
    (fun t => (⟨.inr, continuous_inr⟩ : C(_, _)).comp (g.tri t)) t)
  positive := Sum.elim f.positive g.positive
  mate := sumMate f.mate g.mate
  side := sumSide f.side g.side ∘ Prod.map D.marks.symm id
  isTilePattern := by
    have h := ((f.isTilePattern.sum g.isTilePattern).rename D.marks.symm).map D.bijective_place
      (σ := L.tile) fun a q hq => ?_
    · rwa [show Sum.elim M.sign N.sign ∘ D.marks.symm = L.sign from funext fun a =>
        (D.sign_eq a).symm] at h
    · obtain ⟨a | a, rfl⟩ := D.marks.surjective a
      all_goals rw [Function.comp_apply, Equiv.symm_apply_apply]
      exacts [D.isPart_i.tile_mark a hq, D.isPart_j.tile_mark a hq]
  path q := (exists_unionPath D f g q).choose
  path_corner a b := by
    obtain ⟨a | a, rfl⟩ := D.marks.surjective a
    · refine mk_eq_of_isPart (f := f) D.isPart_i D.injective_i ?_
      exact (exists_unionPath D f g _).choose_spec.1 _ (D.isPart_i.tile_mark a
        ⟨(endBox_mem b).1, (endBox_mem b).2.2⟩)
    · refine mk_eq_of_isPart (f := g) D.isPart_j D.injective_j ?_
      exact (exists_unionPath D f g _).choose_spec.2 _ (D.isPart_j.tile_mark a
        ⟨(endBox_mem b).1, (endBox_mem b).2.2⟩)
  split a := (sumSplit f g (D.marks.symm a)).ofIso (D.degree_eq a) (eqToIso (D.colour_eq a))

theorem union_path_i {q : L.Off} {m : M.Off} (h : q.1 = D.i m.1) (s : unitInterval) :
    (union D f g).path q s = f.path m s :=
  (exists_unionPath D f g q).choose_spec.1 m h s

theorem union_path_j {q : L.Off} {m : N.Off} (h : q.1 = D.j m.1) (s : unitInterval) :
    (union D f g).path q s = g.path m s :=
  (exists_unionPath D f g q).choose_spec.2 m h s

variable {f} in
/-- The degrees of the sides of the triangles of a part. -/
theorem degree_eq_of_isPart {F : Frame L R} {i : M.M → L.M} (H : M.IsPart L i) (hi : Injective i)
    (hc : Continuous i) (hp : ∀ (m : M.Off) h s, F.path ⟨i m.1, h⟩ s = f.path m s) {t : F.Tri}
    {t₀ : f.Tri} (ht : ∀ q, F.tri t q = i (f.tri t₀ q)) (m : Fin 3) :
    F.degree t m = f.degree t₀ m := by
  let e : C(M.Off, L.Off) :=
    ⟨fun m => ⟨i m.1, H.notMem hi m⟩, (hc.comp continuous_subtype_val).subtype_mk _⟩
  have hom : ∀ {y z : X} {p q : Path y z}, (∀ s, p s = q s) → p.Homotopic q := fun h => by
    rw [Path.ext (funext h)]
  have hp' : ∀ {q : L.Off} {m : M.Off} (_ : q = e m) s, F.path q s = f.path m s := by
    rintro _ m rfl s
    exact hp m _ s
  have key : ∀ {g : C(M.Off, X)} (_ : L.charMap.1.comp e = g) {a b : M.Off} {a' b' : L.Off}
      (ha : a' = e a) (hb : b' = e b) (γa : Path (g a) x) (γb : Path (g b) x)
      (_ : ∀ s, F.path a' s = γa s) (_ : ∀ s, F.path b' s = γb s) (p : Path a b) (q : Path a' b')
      (_ : ∀ s, q s = e (p s)), holonomy φ L.charMap.1 (F.path a') (F.path b') q =
        holonomy φ g γa γb p := by
    rintro _ rfl a b a' b' ha hb γa γb hγa hγb p q hq
    exact holonomy_comp φ e L.charMap.1 ha hb _ _ _ _ ⟨congrArg _ ha.symm, hom hγa⟩
      ⟨congrArg _ hb.symm, hom hγb⟩ p q hq
  have ht' : ∀ q, F.off t q = e (f.off t₀ q) := fun q => Subtype.ext (ht q)
  exact key (ContinuousMap.ext fun m => H.1 m _) (ht' _) (ht' _) _ _ (hp' (ht' _)) (hp' (ht' _)) _ _
    fun s => ht' _

/-- **The states of the frame of a disjoint union** are the pairs of states. -/
def unionState : (union D f g).State ≃ f.State × g.State :=
  (Equiv.prodCongr (Colouring.sumEquiv D.injective_i D.injective_j D.isCompl_range.disjoint
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => degree_eq_of_isPart D.isPart_i D.injective_i
      (IsLocalDiffeomorph.contMDiff D.isLocalDiffeomorph_i).continuous
        (fun _ _ => union_path_i D f g rfl) fun _ => rfl)
    (fun _ => degree_eq_of_isPart D.isPart_j D.injective_j
      (IsLocalDiffeomorph.contMDiff D.isLocalDiffeomorph_j).continuous
        (fun _ _ => union_path_j D f g rfl) fun _ => rfl))
    ((Equiv.piCongrLeft (fun a => (sumSplit f g a).ι) D.marks.symm).trans
      (Equiv.sumPiEquivProdPi fun a => (sumSplit f g a).ι))).trans (Equiv.prodProdProdComm _ _ _ _)

/-- **A state of a disjoint union tells the same as its two parts.** -/
theorem graph_union (r : (union D f g).State) {Y : Type} (i : L.M → Y) : (union D f g).graph r i =
    f.graph (unionState D f g r).1 (i ∘ D.i) ⊔ g.graph (unionState D f g r).2 (i ∘ D.j) := by
  refine Prod.ext ?_ ?_
  · refine Eq.trans (congrArg range (funext fun t => ?_)) (Sum.elim_range _ _)
    cases t <;> rfl
  · let κ := Equiv.piCongrLeft (fun a => (sumSplit f g a).ι) D.marks.symm r.2
    have h : ∀ b, (union D f g).slit r i b = (i (L.tile b (1 / 2, 0)),
        ⟨_, splitMap (sumSplit f g (D.marks.symm b)) (κ (D.marks.symm b))⟩) := fun b => by
      have hκ : κ (D.marks.symm b) = r.2 b :=
        Equiv.piCongrLeft_apply_apply (fun a => (sumSplit f g a).ι) D.marks.symm r.2 b
      rw [hκ]
      exact congrArg (Prod.mk _)
        (SlitMap.mk_ofIso (splitMap (sumSplit f g (D.marks.symm b)) (r.2 b)) (D.colour_eq b))
    refine (D.marks.surjective.range_comp _).symm.trans
      (Eq.trans (congrArg range (funext fun a => ?_)) (Sum.elim_range _ _))
    refine (h _).trans ?_
    rw [Equiv.symm_apply_apply]
    rcases a with a | a
    · exact congrArg (Prod.mk · _) (congrArg i (D.isPart_i.tile_mark a TiledSurface.centre_mem))
    · exact congrArg (Prod.mk · _) (congrArg i (D.isPart_j.tile_mark a TiledSurface.centre_mem))

variable {D}

/-- **The frame of a disjoint union in the other order** is the same with other names. -/
theorem isRenamed_swap {D' : N.DisjointUnion M L} (hi : D'.i = D.j) (hj : D'.j = D.i) :
    (union D f g).IsRenamed (union D' g f) fun r =>
      (unionState D f g).symm (unionState D' g f r).swap where
  path q := by
    suffices h : (union D' g f).path q = (union D f g).path q by rw [h]
    ext s
    rcases D.isCompl_range.codisjoint.top_le (mem_univ q.1) with h | h
    · obtain ⟨m, hm⟩ := D.isPart_i.exists_off h
      rw [union_path_i D f g hm, union_path_j D' g f (hj ▸ hm)]
    · obtain ⟨m, hm⟩ := D.isPart_j.exists_off h
      rw [union_path_j D f g hm, union_path_i D' g f (hi ▸ hm)]
  graph_eq r := by
    rw [graph_union, graph_union, Equiv.apply_symm_apply, hi, hj]
    exact sup_comm _ _

variable {K MN NK : LabelledSurface S φ} {MNK : LabelledSurface S φ} (h : Frame K R)

/-- **The frames of a disjoint union of three surfaces** are the same with other names. -/
theorem isRenamed_assoc {D₁ : M.DisjointUnion N MN} {D₂ : MN.DisjointUnion K MNK}
    {E₁ : N.DisjointUnion K NK} {E₂ : M.DisjointUnion NK MNK} (h₁ : D₂.i ∘ D₁.i = E₂.i)
    (h₂ : D₂.i ∘ D₁.j = E₂.j ∘ E₁.i) (h₃ : D₂.j = E₂.j ∘ E₁.j) :
    (union D₂ (union D₁ f g) h).IsRenamed (union E₂ f (union E₁ g h)) fun r =>
      (unionState D₂ _ h).symm ((unionState D₁ f g).symm ((unionState E₂ f _ r).1,
        (unionState E₁ g h (unionState E₂ f _ r).2).1),
          (unionState E₁ g h (unionState E₂ f _ r).2).2) where
  path q := by
    suffices h : (union E₂ f (union E₁ g h)).path q = (union D₂ (union D₁ f g) h).path q by rw [h]
    ext s
    rcases D₂.isCompl_range.codisjoint.top_le (mem_univ q.1) with hq | hq
    · obtain ⟨p, hp⟩ := D₂.isPart_i.exists_off hq
      rw [union_path_i D₂ _ h hp]
      rcases D₁.isCompl_range.codisjoint.top_le (mem_univ p.1) with hq | hq
      · obtain ⟨m, hm⟩ := D₁.isPart_i.exists_off hq
        rw [union_path_i D₁ f g hm]
        exact union_path_i E₂ f _ (hp.trans ((congrArg D₂.i hm).trans (congrFun h₁ m.1))) s
      · obtain ⟨m, hm⟩ := D₁.isPart_j.exists_off hq
        let p' : NK.Off := ⟨E₁.i m.1, E₁.isPart_i.notMem E₁.injective_i m⟩
        have hq' : q.1 = E₂.j p'.1 := hp.trans ((congrArg D₂.i hm).trans (congrFun h₂ m.1))
        rw [union_path_j D₁ f g hm, union_path_j E₂ f _ hq']
        exact union_path_i E₁ g h rfl s
    · obtain ⟨m, hm⟩ := D₂.isPart_j.exists_off hq
      let p' : NK.Off := ⟨E₁.j m.1, E₁.isPart_j.notMem E₁.injective_j m⟩
      have hq' : q.1 = E₂.j p'.1 := hm.trans (congrFun h₃ m.1)
      rw [union_path_j D₂ _ h hm, union_path_j E₂ f _ hq']
      exact union_path_j E₁ g h rfl s
  graph_eq r := by
    rw [graph_union, graph_union, graph_union, graph_union, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact (congrArg₂ (· ⊔ ·) (congrArg (f.graph _) h₁.symm) (congrArg₂ (· ⊔ ·)
      (congrArg (g.graph _) h₂.symm) (congrArg (h.graph _) h₃.symm))).trans (sup_assoc _ _ _).symm

/-- **The frame of a disjoint union with an empty surface** is the same with other names. -/
theorem isRenamed_unit {D : M.DisjointUnion N M} (hN : IsEmpty N.M) (hi : D.i = id) :
    f.IsRenamed (union D f g) fun r => (unionState D f g r).1 where
  path q := Path.ext (funext (union_path_i D f g (congrFun hi q.1).symm)) ▸ .refl _
  graph_eq r := (graph_union D f g r id).trans <| (congrArg₂ (· ⊔ ·) (congrArg (f.graph _) hi)
    (Prod.ext (range_eq_empty_iff.2 ⟨fun t => hN.elim (g.tri t (stdSimplex.vertex 0))⟩)
      (range_eq_empty_iff.2 ⟨fun a => hN.elim (N.tile a (1 / 2, 0))⟩))).trans (sup_bot_eq _)

end Frame

end FurtherTheorems.GraphHQFT

end
