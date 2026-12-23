import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictDGPoints
import Canon.Lemmas.LanglandsTheory.UnitAssociative.JointFactors
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.EdgeUniversalValuePoints
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.EdgeUniversalValueSheaves
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SectionClasses
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TransportChains
import Canon.Lemmas.LanglandsTheory.UnitAssociative.SmallMoves

/-!
# Moves of the level as values of maps of sheaves

Let the points over animated algebras be the chains of a category cofibred in groupoids over
operations and algebras, and let the value of a family at an output be universal.  Over a field
algebra the move of the level at a point, followed by the restriction to a point of the end, is on
classes the tensor product of the sheaves at the start followed by the value of the universal map
of sheaves and by the transport of the sheaf at the end along an edge of dg points.  So the moves
are slot injective, and two of them jointly so, when these maps of sheaves separate classes in the
total degree.

## Main results

* `LanglandsTheory.exists_pointEdge`: the edge of dg points of the end under an edge of the space;
* `LanglandsTheory.exists_moveFactor`: the move and the restriction on classes;
* `LanglandsTheory.restrictedMovesJointlyInjective_of_values`,
  `LanglandsTheory.isSlotInjective_move_of_values`: the two criteria.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators DerivedGeometry DerivedGeometry.Koszul LanglandsSpectral
open SSet.Truncated (HomotopyCategory)

namespace LanglandsTheory

section Edges

variable {C : Type*} [Category* C]

/-- An arrow with given ends. -/
theorem exists_eq_mk₁ (F : ComposableArrows C 1) {A B : C} (h₀ : F.obj 0 = A) (h₁ : F.obj 1 = B) :
    ∃ g : A ⟶ B, F = ComposableArrows.mk₁ g := by
  subst h₀ h₁
  exact ⟨F.hom,
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

/-- The image of an arrow with given chain. -/
theorem map_eq_of_mk₁_comp {D : Type*} [Category* D] (G : C ⥤ D) {A B : C} (g : A ⟶ B) {A' B' : D}
    {g' : A' ⟶ B'} (h : ComposableArrows.mk₁ g ⋙ G = ComposableArrows.mk₁ g') :
    ∃ (hA : G.obj A = A') (hB : B' = G.obj B), G.map g = eqToHom hA ≫ g' ≫ eqToHom hB :=
  ⟨_, _, Functor.congr_hom h (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)⟩

variable {k : Type u} [CommRing k]

/-- Being a tensor product on homology only depends on the edge. -/
theorem isHomologyTensor_ofEq [Algebra ℚ k] {a b a' b' : (moduleFamily k) _⦋0⦌}
    (Θ : SSet.Edge a b) (Θ' : SSet.Edge a' b') (h : Θ'.edge = Θ.edge)
    (hT : ∀ q, (fibre (levelEdgeMap Θ).indexHom q).Nonempty → IsHomologyTensor (levelEdgeMap Θ) q)
    (q : Fin (vertexTuple b').index.card)
    (hq : (fibre (levelEdgeMap Θ').indexHom q).Nonempty) :
    IsHomologyTensor (levelEdgeMap Θ') q := by
  obtain rfl : a' = a := Θ'.src_eq.symm.trans ((congrArg _ h).trans Θ.src_eq)
  obtain rfl : b' = b := Θ'.tgt_eq.symm.trans ((congrArg _ h).trans Θ.tgt_eq)
  obtain rfl : Θ' = Θ := SSet.Edge.ext h
  exact hT q hq

/-- **A move followed by a restriction as a tensor product followed by two maps with one input.**
On classes the two short edges of a triangle give the class of the long edge. -/
theorem classValue_of_triangles [Algebra ℚ k] {a b c d z : (moduleFamily k) _⦋0⦌}
    {M : SSet.Edge a b} {R : SSet.Edge b z} {L : SSet.Edge a z} {G : SSet.Edge a d}
    {T : SSet.Edge d z} {Θ : SSet.Edge a c} {D : SSet.Edge c d}
    (T₁ : SSet.Edge.CompStruct M R L) (T₂ : SSet.Edge.CompStruct G T L)
    (T₃ : SSet.Edge.CompStruct Θ D G)
    {j : Fin (vertexTuple b).index.card} {l : Fin (vertexTuple z).index.card}
    {q : Fin (vertexTuple c).index.card} {i : Fin (vertexTuple d).index.card}
    (hR : fibre (levelEdgeMap R).indexHom l = {j}) (hT : fibre (levelEdgeMap T).indexHom l = {i})
    (hD : fibre (levelEdgeMap D).indexHom i = {q}) :
    fibre (levelEdgeMap Θ).indexHom q = fibre (levelEdgeMap M).indexHom j ∧
      ∀ {e : Fin (vertexTuple a).index.card → ℤ}
        (ξ : ∀ c, ((vertexTuple a).obj c).homology (e c)),
        (⟨_, unaryClass (levelEdgeMap R) l hR _ (classValue (levelEdgeMap M) j ξ)⟩ :
            Σ n, ((vertexTuple z).obj l).homology n) =
          ⟨_, unaryClass (levelEdgeMap T) l hT _
            (unaryClass (levelEdgeMap D) i hD _ (classValue (levelEdgeMap Θ) q ξ))⟩ := by
  refine ⟨?_, fun ξ => ?_⟩
  · rw [← fibre_comp_eq _ l hR, levelEdgeMap_comp_indexHom T₁, ← levelEdgeMap_comp_indexHom T₂,
      fibre_comp_eq _ l hT, ← levelEdgeMap_comp_indexHom T₃, fibre_comp_eq _ i hD]
  · refine (apply_classValue_triangle T₁ hR
      (fun n x => (⟨n, x⟩ : Σ n, ((vertexTuple z).obj l).homology n)) ξ).symm.trans ?_
    refine (apply_classValue_triangle T₂ hT
      (fun n x => (⟨n, x⟩ : Σ n, ((vertexTuple z).obj l).homology n)) ξ).trans ?_
    exact apply_classValue_triangle T₃ hD
      (fun n x => (⟨n, unaryClass (levelEdgeMap T) l hT n x⟩ :
        Σ n, ((vertexTuple z).obj l).homology n)) ξ

/-- **Jointly injective moves from two factorisations through maps with one input**: if on classes
each move followed by the restriction is a tensor product followed by two maps with one input, and
the composites of these separate classes of the degree, the moves are jointly injective. -/
theorem isJointlyInjective_of_two_steps {A A' B B' D D' K K' C' : ModuleTuple.{u} k}
    {G : A ⟶ B} {G' : A' ⟶ B'} {R : B ⟶ C'} {R' : B' ⟶ C'} {l : Fin C'.index.card}
    {j : Fin B.index.card} {j' : Fin B'.index.card}
    (hR : fibre R.indexHom l = {j}) (hR' : fibre R'.indexHom l = {j'})
    {Θ : A ⟶ D} {p : Fin D.index.card} {f : D ⟶ K} {i : Fin K.index.card} {g : K ⟶ C'}
    (hf : fibre f.indexHom i = {p}) (hg : fibre g.indexHom l = {i})
    {Θ' : A' ⟶ D'} {p' : Fin D'.index.card} {f' : D' ⟶ K'} {i' : Fin K'.index.card} {g' : K' ⟶ C'}
    (hf' : fibre f'.indexHom i' = {p'}) (hg' : fibre g'.indexHom l = {i'})
    (hfib : fibre Θ.indexHom p = fibre G.indexHom j)
    (hΘ : IsHomologyTensor Θ p) (hA : IsField A.alg.zeroHomology)
    {e : Fin A.index.card → ℤ} {e' : Fin A'.index.card → ℤ}
    (hval : ∀ ξ : ∀ c, (A.obj c).homology (e c),
      (⟨_, unaryClass R l hR _ (classValue G j ξ)⟩ : Σ n, (C'.obj l).homology n) =
        ⟨_, unaryClass g l hg _ (unaryClass f i hf _ (classValue Θ p ξ))⟩)
    (hval' : ∀ ξ : ∀ c, (A'.obj c).homology (e' c),
      (⟨_, unaryClass R' l hR' _ (classValue G' j' ξ)⟩ : Σ n, (C'.obj l).homology n) =
        ⟨_, unaryClass g' l hg' _ (unaryClass f' i' hf' _ (classValue Θ' p' ξ))⟩)
    {N : ℤ} (hN : ∑ c ∈ fibre G.indexHom j, e c = N)
    (hinj : ∀ (u : (D.obj p).homology N) (u' : (D'.obj p').homology N),
      unaryClass g l hg N (unaryClass f i hf N u) =
        unaryClass g' l hg' N (unaryClass f' i' hf' N u') → u = 0) :
    IsJointlyInjective G G' hR hR' e e' := by
  rw [← hfib] at hN
  subst hN
  exact isJointlyInjective_of_factors hR hR' hfib hΘ hA
    (fun n => (unaryClass g l hg n).comp (unaryClass f i hf n))
    (fun n => (unaryClass g' l hg' n).comp (unaryClass f' i' hf' n)) hval hval' hinj

/-- Having one position over each only depends on the edge. -/
theorem fibre_singleton_ofEq [Algebra ℚ k] {a b a' b' : (moduleFamily k) _⦋0⦌}
    (R : SSet.Edge a b) (R' : SSet.Edge a' b') (h : R'.edge = R.edge)
    (hR : ∀ l j, fibre (levelEdgeMap R).indexHom l = {j})
    (l : Fin (vertexTuple b').index.card) (j : Fin (vertexTuple a').index.card) :
    fibre (levelEdgeMap R').indexHom l = {j} := by
  obtain rfl : a' = a := R'.src_eq.symm.trans ((congrArg _ h).trans R.src_eq)
  obtain rfl : b' = b := R'.tgt_eq.symm.trans ((congrArg _ h).trans R.tgt_eq)
  obtain rfl : R' = R := SSet.Edge.ext h
  exact hR l j

/-- **A move with such a factorisation is slot injective** where the composite of the two maps
with one input is injective. -/
theorem isSlotInjective_of_two_steps {A B D K C' : ModuleTuple.{u} k} {G : A ⟶ B} {R : B ⟶ C'}
    {l : Fin C'.index.card} {j : Fin B.index.card} (hR : fibre R.indexHom l = {j})
    {Θ : A ⟶ D} {p : Fin D.index.card} {f : D ⟶ K} {i : Fin K.index.card} {g : K ⟶ C'}
    (hf : fibre f.indexHom i = {p}) (hg : fibre g.indexHom l = {i})
    (hfib : fibre Θ.indexHom p = fibre G.indexHom j)
    (hΘ : IsHomologyTensor Θ p) (hA : IsField A.alg.zeroHomology)
    {e : Fin A.index.card → ℤ}
    (hval : ∀ ξ : ∀ c, (A.obj c).homology (e c),
      (⟨_, unaryClass R l hR _ (classValue G j ξ)⟩ : Σ n, (C'.obj l).homology n) =
        ⟨_, unaryClass g l hg _ (unaryClass f i hf _ (classValue Θ p ξ))⟩)
    {N : ℤ} (hN : ∑ c ∈ fibre G.indexHom j, e c = N)
    (hinj : ∀ u : (D.obj p).homology N,
      unaryClass g l hg N (unaryClass f i hf N u) = 0 → u = 0) :
    IsSlotInjective G j e := by
  rw [← hfib] at hN
  subst hN
  intro x hx
  have h0 : classValue G j (fun c => QuotientAddGroup.mk (x c)) = 0 := by
    rw [classValue_mk]
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 hx)
  have h := hval fun c => QuotientAddGroup.mk (x c)
  rw [h0, map_zero] at h
  exact hfib ▸ hΘ.exists_mem_boundaries hA x
    (hinj _ ((congrArg (fun u : Σ n, (C'.obj l).homology n => u.2 = 0) h).mp rfl))

end Edges

section Leaves

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {σ : ComposableArrows O 1}
  {r : Fin (π.obj (σ.obj 1)).card} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {k : Type u} [CommRing k] {β : W ⟶ DGAlgebra k} {s : partPoints ω σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) σ s) {b : W _⦋0⦌}
  (hb : ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj (startPart r)))

include hs in
/-- **The move at an output has all positions as its inputs**, and there are some if a position
lies over the output. -/
theorem fibre_move_eq_univ (j : Fin _) :
    fibre (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r b hb).map s)).indexHom
        j = Finset.univ ∧
      ((∃ c, positionMap π (σ.map (homOfLE (Fin.zero_le 1))) c = some r) →
        (Finset.univ : Finset (Fin (vertexTuple (s.app _
          (pointOf (startPart r) b hb).point)).index.card)).Nonempty) := by
  have hr : (raisedPart r).leaves = {r} := by
    ext c
    rw [SubOperation.mem_leaves, Finset.mem_singleton]
    rw [show σ.map (homOfLE (raisedPart r).le_last) = 𝟙 _ from σ.map_id _, positionMap_id,
      Option.some.injEq]
  refine ⟨Finset.eq_univ_of_forall fun c => ?_, fun ⟨c, hc⟩ => ?_⟩
  · obtain ⟨c, rfl⟩ := (leafPosition hs (pointOf (startPart r) b hb)).surjective c
    obtain ⟨d, rfl⟩ := (leafPosition hs (pointOf (raisedPart r) b hb)).surjective j
    rw [mem_fibre, indexHom_eq_leavesMap hs (fst_moveEdge ..)]
    refine congrArg (Option.map _) ((leavesMap_eq_some_iff _).2 ?_)
    have hd := Finset.orderEmbOfFin_mem (raisedPart r).leaves rfl d
    have hd' : (raisedPart r).leaves.orderEmbOfFin rfl d = r :=
      Finset.mem_singleton.1 ((congrArg (_ ∈ ·) hr).mp hd)
    refine Eq.trans ?_ (congrArg some hd'.symm)
    exact SubOperation.mem_leaves.1 (Finset.orderEmbOfFin_mem (startPart r).leaves rfl c)
  · have hm : c ∈ (startPart r).leaves := SubOperation.mem_leaves.2 hc
    exact ⟨leafPosition hs (pointOf (startPart r) b hb)
      ⟨0, Finset.card_pos.2 ⟨c, hm⟩⟩, Finset.mem_univ _⟩

include hs in
/-- **A restriction to the end has one position over each.** -/
theorem fibre_restriction_eq {y : W _⦋0⦌}
    (hy : ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj (endPart r)))
    (R : SSet.Edge (pointOf (raisedPart r) b hb).point (pointOf (endPart r) y hy).point)
    (hR : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ R.edge =
      ComposableArrows.mk₁ (endHom r))
    (l : Fin _) (j : Fin _) : fibre (levelEdgeMap (R.map s)).indexHom l = {j} := by
  have hone : ∀ x : SubOperation π σ, x.level = 1 → x.last = 1 → x.root ≍ r →
      ∀ e : Fin x.leaves.card, x.leaves.orderEmbOfFin rfl e ≍ r := by
    rintro ⟨i, l, j, hil, hlj, r'⟩ (rfl : l = 1) (rfl : j = 1) (hr : r' ≍ r) e
    obtain rfl := eq_of_heq hr
    have h := SubOperation.mem_leaves.1 (Finset.orderEmbOfFin_mem _ rfl e)
    rw [show σ.map (homOfLE hlj) = 𝟙 _ from σ.map_id _, positionMap_id, Option.some.injEq] at h
    exact heq_of_eq h
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun c _ => ?_⟩
  · obtain ⟨c, rfl⟩ := (leafPosition hs (pointOf (raisedPart r) b hb)).surjective j
    obtain ⟨d, rfl⟩ := (leafPosition hs (pointOf (endPart r) y hy)).surjective l
    rw [mem_fibre, indexHom_eq_leavesMap hs hR]
    refine congrArg (Option.map _) ((leavesMap_eq_some_iff _).2 ?_)
    rw [eq_of_heq (hone (raisedPart r) rfl rfl HEq.rfl c),
      eq_of_heq (hone (endPart r) rfl rfl HEq.rfl d)]
    exact positionMap_levelEq (endHom r) r
  · obtain ⟨c, rfl⟩ := (leafPosition hs (pointOf (raisedPart r) b hb)).surjective c
    obtain ⟨c', rfl⟩ := (leafPosition hs (pointOf (raisedPart r) b hb)).surjective j
    exact congrArg _ ((raisedPart r).leaves.orderEmbOfFin rfl |>.injective
      (eq_of_heq ((hone _ rfl rfl HEq.rfl c).trans (hone _ rfl rfl HEq.rfl c').symm)))

end Leaves

section PullbackTriangles

variable {W C N A M T : SSet.{u + 1}} {ω : W ⟶ N} {a : W ⟶ A} {c : W ⟶ C} {f₁ : C ⟶ N}
  {f₂ : C ⟶ M} {red : A ⟶ M} {t : T ⟶ A}
  (hc : IsPullback c (lift ω a) (lift f₁ f₂) (N ◁ red))

include hc in
/-- Simplices of a pullback over a product, over a map to its second factor, are equal when their
first components and the simplices over that map are. -/
theorem eq_of_pullback_chains {d : SimplexCategoryᵒᵖ} {z z' : (pullback a t).obj d}
    (h₁ : c.app d ((pullback.fst a t).app d z) = c.app d ((pullback.fst a t).app d z'))
    (h₂ : (pullback.snd a t).app d z = (pullback.snd a t).app d z') : z = z' := by
  have hcω : c ≫ f₁ = ω := by simpa using congrArg (· ≫ fst _ _) hc.w
  have hca : ∀ u : (pullback a t).obj d, a.app d ((pullback.fst a t).app d u) =
      t.app d ((pullback.snd a t).app d u) := fun u =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := a) (g := t)) d) u
  refine app_ext_of_isPullback (IsPullback.of_hasPullback a t)
    (app_ext_of_isPullback hc h₁ (Prod.ext ?_ ?_)) h₂
  · exact (congrArg (fun m => m.app d ((pullback.fst a t).app d z)) hcω).symm.trans
      ((congrArg (f₁.app d) h₁).trans
        (congrArg (fun m => m.app d ((pullback.fst a t).app d z')) hcω))
  · exact (hca z).trans ((congrArg _ h₂).trans (hca z').symm)

include hc in
/-- The second components of the chains are those of the simplices over the map. -/
theorem app_chains_snd {d : SimplexCategoryᵒᵖ} (u : (pullback a t).obj d) :
    f₂.app d (c.app d ((pullback.fst a t).app d u)) =
      (t ≫ red).app d ((pullback.snd a t).app d u) := by
  have hca : c ≫ f₂ = a ≫ red := by simpa using congrArg (· ≫ snd _ _) hc.w
  refine (congrArg (fun m => m.app d ((pullback.fst a t).app d u)) hca).trans ?_
  exact congrArg (red.app d) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (pullback.condition (f := a) (g := t)) d) u)

include hc in
/-- **Edges of such a pullback over one vertex fill a triangle** when their first components do,
where triangles of the base are determined by two faces. -/
theorem exists_triangle_of_chains
    (hM : ∀ {S S' : M _⦋2⦌}, M.δ 2 S = M.δ 2 S' → M.δ 0 S = M.δ 0 S' → S = S')
    {A₀ : T _⦋0⦌} {w₂ w₀ w₁ : (pullback a t) _⦋1⦌}
    (h₂ : (pullback.snd a t).app _ w₂ = T.σ 0 A₀) (h₀ : (pullback.snd a t).app _ w₀ = T.σ 0 A₀)
    (h₁ : (pullback.snd a t).app _ w₁ = T.σ 0 A₀) (Z : C _⦋2⦌)
    (z₂ : C.δ 2 Z = c.app _ ((pullback.fst a t).app _ w₂))
    (z₀ : C.δ 0 Z = c.app _ ((pullback.fst a t).app _ w₀))
    (z₁ : C.δ 1 Z = c.app _ ((pullback.fst a t).app _ w₁)) :
    ∃ S : (pullback a t) _⦋2⦌, (pullback a t).δ 2 S = w₂ ∧ (pullback a t).δ 0 S = w₀ ∧
      (pullback a t).δ 1 S = w₁ := by
  let AA : T _⦋2⦌ := T.σ 0 (T.σ 0 A₀)
  have hAA : ∀ i : Fin 3, T.δ i AA = T.σ 0 A₀ := fun i => by
    fin_cases i
    · exact SSet.δ_comp_σ_self_apply (i := 0) _
    · exact SSet.δ_comp_σ_succ_apply (i := 0) _
    · exact (SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).trans
        (congrArg _ (SSet.δ_comp_σ_succ_apply (i := 0) _))
  have face : ∀ (i : Fin 3) (u : (pullback a t) _⦋1⦌), (pullback.snd a t).app _ u = T.σ 0 A₀ →
      C.δ i Z = c.app _ ((pullback.fst a t).app _ u) →
      M.δ i (f₂.app _ Z) = M.δ i ((t ≫ red).app _ AA) := by
    intro i u hu hz
    refine (SSet.δ_naturality_apply f₂ i Z).symm.trans ((congrArg _ hz).trans ?_)
    refine (app_chains_snd hc u).trans ?_
    exact (congrArg ((t ≫ red).app _) (hu.trans (hAA i).symm)).trans
      (SSet.δ_naturality_apply (t ≫ red) i AA)
  obtain ⟨S₀, hS₀c, hS₀⟩ := exists_app_of_isPullback hc (Δ := op ⦋2⦌) Z
    ((f₁.app _ Z, t.app _ AA) : (N ⊗ A) _⦋2⦌)
    (Prod.ext rfl (hM (face 2 w₂ h₂ z₂) (face 0 w₀ h₀ z₀)))
  obtain ⟨S, hS₁, hS₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback a t)
    (Δ := op ⦋2⦌) S₀ AA (congrArg Prod.snd hS₀)
  have hfaces : ∀ (i : Fin 3) (u : (pullback a t) _⦋1⦌),
      (pullback.snd a t).app _ u = T.σ 0 A₀ → C.δ i Z = c.app _ ((pullback.fst a t).app _ u) →
      (pullback a t).δ i S = u := by
    intro i u hu hz
    refine eq_of_pullback_chains hc ?_ ?_
    · rw [SSet.δ_naturality_apply, hS₁, SSet.δ_naturality_apply, hS₀c]
      exact hz
    · rw [SSet.δ_naturality_apply, hS₂, hAA, hu]
  exact ⟨S, hfaces 2 w₂ h₂ z₂, hfaces 0 w₀ h₀ z₀, hfaces 1 w₁ h₁ z₁⟩

end PullbackTriangles

section PartFamily

/-- The family of the sections at a vertex at a degenerate edge of sections. -/
theorem sectionFamily_app_degenerate {E' S T K' : SSet.{u + 1}} (q : E' ⟶ S) (g : K' ⊗ T ⟶ S)
    (t : T _⦋0⦌) (e : K' _⦋1⦌) (y : (MarkedPair.sectionsAt q g t : SSet.{u + 1}) _⦋0⦌) :
    (MarkedPair.sectionFamily q g t).app _
        ((e, (MarkedPair.sectionsAt q g t : SSet.{u + 1}).σ 0 y) :
        (K' ⊗ (MarkedPair.sectionsAt q g t : SSet.{u + 1})) _⦋1⦌) =
      (familiesMap q g).app _ ((e, (coCartesianSections q g : SSet.{u + 1}).σ 0 y.1) :
        (K' ⊗ (coCartesianSections q g : SSet.{u + 1})) _⦋1⦌) :=
  congrArg (fun m => m.app (op ⦋1⦌) ((e, (MarkedPair.sectionsAt q g t : SSet.{u + 1}).σ 0 y) :
      (K' ⊗ (MarkedPair.sectionsAt q g t : SSet.{u + 1})) _⦋1⦌))
    (MonoidalClosed.uncurry_natural_left (MarkedPair.sectionsAt q g t).ι
      ((coCartesianSections q g).ι ≫ fst _ _))

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {n : ℕ}
  {σ : ComposableArrows O n} {B E W K : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {p : E ⟶ B ⊗ NFin.{u + 1}} {s : partPoints ω σ ⟶ E}
  (hs : IsCorrespondenceSection ω β p σ s) {x : SubOperation π σ} {a : K ⟶ B}
  (f : K ⟶ partSpace ω x) (hf : f ≫ partSpace.base ω β x = a)

/-- The family of the value at a part pulled back along a map is the section at its points over
the part. -/
theorem familiesMap_sectionsPullback_partValue (e : K _⦋1⦌) {P : (partPoints ω σ) _⦋1⦌}
    (hP₁ : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ P =
      ComposableArrows.mk₁ (𝟙 x))
    (hP₂ : (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ P =
      (pullback.snd _ ω).app _ (f.app _ e)) :
    (familiesMap p (a ▷ NFin.{u + 1})).app _ ((e, (sectionsOn p a : SSet.{u + 1}).σ 0
        ((sectionsPullback p f hf).app _ (SSet.yonedaEquiv (partValue x hs)))) :
      (K ⊗ (sectionsOn p a : SSet.{u + 1})) _⦋1⦌) = s.app _ P := by
  let pv := partValue x hs
  let pt : (Δ[0] : SSet.{u + 1}) _⦋1⦌ := (Δ[0] : SSet.{u + 1}).σ 0 (SSet.yonedaEquiv (𝟙 _))
  have h₂ : (sectionsOn p a : SSet.{u + 1}).σ 0
      ((sectionsPullback p f hf).app _ (SSet.yonedaEquiv pv)) =
        (pv ≫ sectionsPullback p f hf).app _ pt :=
    (SSet.σ_naturality_apply (pv ≫ sectionsPullback p f hf) 0 _).symm
  refine (congrArg (fun w => (familiesMap p (a ▷ NFin.{u + 1})).app (op ⦋1⦌)
    ((e, w) : (K ⊗ (sectionsOn p a : SSet.{u + 1})) _⦋1⦌)) h₂).trans ?_
  refine (family_sectionsPullback_app f hf pv ((e, pt) : (K ⊗ Δ[0]) _⦋1⦌)).trans ?_
  have key : partSpace ω x ◁ pv ≫ familiesMap p (partSpace.base ω β x ▷ NFin.{u + 1}) =
      partsPoints (partVertex x) (fst _ _ ≫ pullback.snd _ _) (partVertex_toOperation x) ≫ s :=
    (MonoidalClosed.uncurry_natural_left pv
      ((coCartesianSections p (partSpace.base ω β x ▷ NFin.{u + 1})).ι ≫ fst _ _)).symm.trans
        (uncurry_partsValue (partVertex x) _ (partVertex_toOperation x) _ (Category.assoc _ _ _) hs)
  refine (congrArg (fun m => m.app (op ⦋1⦌) ((f.app _ e, pt) : (partSpace ω x ⊗ Δ[0]) _⦋1⦌))
    key).trans ?_
  refine congrArg (s.app _) (app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_)
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
      partsPoints (partVertex x) (fst _ _ ≫ pullback.snd _ _) (partVertex_toOperation x) ≫ _ = _)
        (op ⦋1⦌)) ((f.app _ e, pt) : (partSpace ω x ⊗ Δ[0]) _⦋1⦌)).trans (Eq.trans ?_ hP₁.symm)
    exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
      partsPoints (partVertex x) (fst _ _ ≫ pullback.snd _ _) (partVertex_toOperation x) ≫ _ = _)
        (op ⦋1⦌)) ((f.app _ e, pt) : (partSpace ω x ⊗ Δ[0]) _⦋1⦌)).trans hP₂.symm

end PartFamily

section MoveTriangles

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {σ : ComposableArrows O 1}
  {r : Fin (π.obj (σ.obj 1)).card} {V : SSet.{u + 1}} {ω : V ⟶ nerve (Operation π)}
  {B E : SSet.{u + 1}} {β : V ⟶ B}

/-- The operations of a restriction to the end are those of the map to the end. -/
theorem toOperation_endHom :
    (SubOperation.toOperation σ).map (endHom r) = (SubOperation.toOperation σ).map (pushHom r) :=
  Operation.Hom.ext rfl rfl

/-- An edge from the raised part to the end lies over the restriction, and its edge of the space
over the operations of the map to the end. -/
theorem restriction_data {b y : V _⦋0⦌}
    {hb : ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj (raisedPart r))}
    {hy : ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj (endPart r))}
    (R : SSet.Edge (pointOf (raisedPart r) b hb).point (pointOf (endPart r) y hy).point)
    {w : V _⦋1⦌}
    (hR : (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ R.edge = w) :
    (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ R.edge =
        ComposableArrows.mk₁ (endHom r) ∧
      V.δ 1 w = b ∧ V.δ 0 w = y ∧
      ω.app _ w = ComposableArrows.mk₁ ((SubOperation.toOperation σ).map (pushHom r)) := by
  let P := pullback.snd (nerveMap (SubOperation.toOperation σ)) ω
  let D := pullback.fst (nerveMap (SubOperation.toOperation σ)) ω
  have hfst : D.app _ R.edge = ComposableArrows.mk₁ (endHom r) :=
    ComposableArrows.ext₁
      (congrArg (fun F : ComposableArrows (SubOperation π σ) 0 => F.obj 0)
        ((SSet.δ_naturality_apply D 1 R.edge).symm.trans
          ((congrArg _ R.src_eq).trans (pointOf (raisedPart r) b hb).fst_point)))
      (congrArg (fun F : ComposableArrows (SubOperation π σ) 0 => F.obj 0)
        ((SSet.δ_naturality_apply D 0 R.edge).symm.trans
          ((congrArg _ R.tgt_eq).trans (pointOf (endPart r) y hy).fst_point)))
      (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)
  refine ⟨hfst, ?_, ?_, ?_⟩
  · rw [← hR, ← SSet.δ_naturality_apply, R.src_eq]
    exact val_pointOf (raisedPart r) b hb
  · rw [← hR, ← SSet.δ_naturality_apply, R.tgt_eq]
    exact val_pointOf (endPart r) y hy
  · subst hR
    refine ((ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := nerveMap (SubOperation.toOperation σ)) (g := ω)) (op ⦋1⦌)) R.edge).symm.trans
        (congrArg ((nerveMap (SubOperation.toOperation σ)).app _) hfst)).trans ?_
    exact ComposableArrows.ext₁ rfl rfl
      (toOperation_endHom.symm.trans ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The path of a transport at a point: its operations, base and ends. -/
theorem transportPath_data (T : PartTransport ω β (pushHom r))
    (z : (partSpace ω (startPart r)) _⦋0⦌) {w : V _⦋1⦌}
    (hw : T.path.app _ (((partSpace ω (startPart r)).σ 0 z, SSet.yonedaEquiv (𝟙 Δ[1])) :
      (partSpace ω (startPart r) ⊗ Δ[1]) _⦋1⦌) = w) :
    ω.app _ w = ComposableArrows.mk₁ ((SubOperation.toOperation σ).map (pushHom r)) ∧
      β.app _ w = B.σ 0 (β.app _ ((pullback.snd _ ω).app _ z)) ∧
      V.δ 1 w = (pullback.snd _ ω).app _ z ∧
      V.δ 0 w = (pullback.snd _ ω).app _ (T.target.app _ z) := by
  subst hw
  let q : (partSpace ω (startPart r) ⊗ Δ[1]) _⦋1⦌ :=
    ((partSpace ω (startPart r)).σ 0 z, SSet.yonedaEquiv (𝟙 Δ[1]))
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app T.path_toOperation (op ⦋1⦌)) q).trans ?_
    refine (congrArg ((nerveMap (SubOperation.toOperation σ)).app _)
      ((SSet.yonedaEquiv_comp _ (partEdge (pushHom r))).symm.trans
        ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans
          (Equiv.apply_symm_apply _ _)))).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app T.path_base (op ⦋1⦌)) q).trans ?_
    exact SSet.σ_naturality_apply (partSpace.base ω β (startPart r)) 0 z
  · refine (SSet.δ_naturality_apply T.path 1 q).symm.trans (Eq.trans (congrArg (T.path.app _) ?_)
      (ConcreteCategory.congr_hom (NatTrans.congr_app T.ι₀_path (op ⦋0⦌)) z))
    refine Prod.ext
      (SSet.δ_comp_σ_succ_apply (S := partSpace ω (startPart r)) (i := (0 : Fin 1)) z) ?_
    exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl
  · refine (SSet.δ_naturality_apply T.path 0 q).symm.trans (Eq.trans (congrArg (T.path.app _) ?_)
      (ConcreteCategory.congr_hom (NatTrans.congr_app T.ι₁_path (op ⦋0⦌)) z))
    refine Prod.ext
      (SSet.δ_comp_σ_self_apply (S := partSpace ω (startPart r)) (i := (0 : Fin 1)) z) ?_
    exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl

/-- **The two triangles over a restriction to the end**: the move and the restriction, and a map
to the end followed by an edge over it, have one long edge. -/
theorem exists_moveTriangles {b y y₁ : V _⦋0⦌}
    {hb : ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj (startPart r))}
    {hy : ω.app _ y = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj (endPart r))}
    (hy₁ : ω.app _ y₁ = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj (endPart r)))
    (R : SSet.Edge (pointOf (raisedPart r) b hb).point (pointOf (endPart r) y hy).point)
    {w w₂ w₀ : V _⦋1⦌}
    (hR : (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ R.edge = w)
    (h₂ : ω.app _ w₂ = ComposableArrows.mk₁ ((SubOperation.toOperation σ).map (pushHom r)))
    (h₂₁ : V.δ 1 w₂ = b) (h₂₀ : V.δ 0 w₂ = y₁)
    (h₀ : ω.app _ w₀ = ComposableArrows.mk₁ (𝟙 ((SubOperation.toOperation σ).obj (endPart r))))
    (h₀₁ : V.δ 1 w₀ = y₁) (h₀₀ : V.δ 0 w₀ = y)
    {t : V _⦋2⦌} (ht₂ : V.δ 2 t = w₂) (ht₀ : V.δ 0 t = w₀) (ht₁ : V.δ 1 t = w) :
    ∃ (h : SSet.Edge (pointOf (startPart r) b hb).point (pointOf (endPart r) y₁ hy₁).point)
      (G : SSet.Edge (pointOf (endPart r) y₁ hy₁).point (pointOf (endPart r) y hy).point)
      (L : SSet.Edge (pointOf (startPart r) b hb).point (pointOf (endPart r) y hy).point),
      (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ h.edge =
          ComposableArrows.mk₁ (pushHom r) ∧
      (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ h.edge = w₂ ∧
      (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ G.edge =
          ComposableArrows.mk₁ (𝟙 (endPart r)) ∧
      (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ G.edge = w₀ ∧
      Nonempty (SSet.Edge.CompStruct
        (moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r b hb) R L) ∧
      Nonempty (SSet.Edge.CompStruct h G L) := by
  obtain ⟨hfst, hw₁, hw₀, hwσ⟩ := restriction_data R hR
  have h₀' : ω.app _ w₀ =
      ComposableArrows.mk₁ ((SubOperation.toOperation σ).map (𝟙 (endPart r))) :=
    h₀.trans (congrArg ComposableArrows.mk₁ ((SubOperation.toOperation σ).map_id _).symm)
  obtain ⟨h, hh, hhw⟩ := exists_edge (pushHom r) w₂ h₂ (pointOf (startPart r) b hb)
    (pointOf (endPart r) y₁ hy₁) (h₂₁.trans (val_pointOf (startPart r) b hb).symm)
    (h₂₀.trans (val_pointOf (endPart r) y₁ hy₁).symm)
  obtain ⟨G, hG, hGw⟩ := exists_edge (𝟙 (endPart r)) w₀ h₀' (pointOf (endPart r) y₁ hy₁)
    (pointOf (endPart r) y hy) (h₀₁.trans (val_pointOf (endPart r) y₁ hy₁).symm)
    (h₀₀.trans (val_pointOf (endPart r) y hy).symm)
  obtain ⟨L, hL, hLw⟩ := exists_edge (pushHom r) w hwσ (pointOf (startPart r) b hb)
    (pointOf (endPart r) y hy) (hw₁.trans (val_pointOf (startPart r) b hb).symm)
    (hw₀.trans (val_pointOf (endPart r) y hy).symm)
  have htσ : ω.app _ t = ComposableArrows.mk₂ ((SubOperation.toOperation σ).map (pushHom r))
      ((SubOperation.toOperation σ).map (𝟙 (endPart r))) := by
    refine Hecke.nerve_triangle_ext ?_ ?_
    · exact ((SSet.δ_naturality_apply ω 2 t).symm.trans ((congrArg _ ht₂).trans h₂)).trans
        (nerve.δ₂_mk₂_eq _ _).symm
    · exact ((SSet.δ_naturality_apply ω 0 t).symm.trans ((congrArg _ ht₀).trans h₀')).trans
        (nerve.δ₀_mk₂_eq _ _).symm
  refine ⟨h, G, L, hh, hhw, hG, hGw, ?_, nonempty_compStruct (pushHom r) (𝟙 (endPart r)) t htσ hh
    hG (hL.trans (congrArg ComposableArrows.mk₁ (Category.comp_id _).symm))
    (ht₂.trans hhw.symm) (ht₀.trans hGw.symm) (ht₁.trans hLw.symm)⟩
  refine nonempty_compStruct (moveHom σ le_rfl (Fin.zero_le 1) le_rfl r) (endHom r) (V.σ 0 w)
    ?_ (fst_moveEdge ..) hfst
    (hL.trans (congrArg ComposableArrows.mk₁ (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)))
    ?_ ?_ ?_
  · refine (SSet.σ_naturality_apply ω 0 w).trans ((congrArg _ hwσ).trans ?_)
    exact (σ₀_mk₁ rfl _).trans (congrArg₂
      (fun u u' => ComposableArrows.mk₂ (X₁ := (SubOperation.toOperation σ).obj (startPart r)) u u')
      (toOperation_moveHom σ le_rfl (Fin.zero_le 1) le_rfl r) toOperation_endHom).symm
  · exact ((SSet.δ_comp_σ_of_gt_apply (S := V) (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)
      w).trans (congrArg _ hw₁)).trans (snd_moveEdge ..).symm
  · exact (SSet.δ_comp_σ_self_apply (S := V) (0 : Fin 2) w).trans hR.symm
  · exact (SSet.δ_comp_σ_succ_apply (S := V) (0 : Fin 2) w).trans hLw.symm

variable {k : Type u} [Field k] [CharZero k] {β' : V ⟶ DGAlgebra k}
  {s : partPoints ω σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection ω β' (moduleFamilyProj k) σ s) {K : SSet.{u + 1}}
  {κ : K ⟶ DGAlgebra k}

omit [CharZero k] in
/-- The value at a point of the edge of a transport is the section at any edge over the same
path. -/
theorem evalEdge_valueEdge_eq (T : PartTransport ω β' (pushHom r))
    (f : K ⟶ partSpace ω (startPart r)) (hf : f ≫ partSpace.base ω β' (startPart r) = κ)
    (v : K _⦋0⦌) {P Q : (partPoints ω σ) _⦋0⦌} (h : SSet.Edge P Q)
    (h₁ : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ h.edge =
      ComposableArrows.mk₁ (pushHom r))
    (h₂ : (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ h.edge =
      T.path.app _ (((partSpace ω (startPart r)).σ 0 (f.app _ v), SSet.yonedaEquiv (𝟙 Δ[1])) :
        (partSpace ω (startPart r) ⊗ Δ[1]) _⦋1⦌)) :
    (evalEdge ((T.valueEdge hs).map (sectionsPullback (moduleFamilyProj k) f hf)) v).edge =
      (h.map s).edge := by
  refine (evalEdge_valueEdge hs T f hf v).trans (congrArg (s.app _) ?_)
  refine (congrArg (fun u => (partsPoints (partEdge (pushHom r)) T.path T.path_toOperation).app _
    ((u, SSet.yonedaEquiv (𝟙 Δ[1])) : (partSpace ω (startPart r) ⊗ Δ[1]) _⦋1⦌))
    (SSet.σ_naturality_apply f 0 v)).trans ?_
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
  · refine Eq.trans ?_ h₁.symm
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
      partsPoints (partEdge (pushHom r)) T.path T.path_toOperation ≫ _ = _) (op ⦋1⦌)) _).trans ?_
    exact (SSet.yonedaEquiv_comp _ (partEdge (pushHom r))).symm.trans
      ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans (Equiv.apply_symm_apply _ _))
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
      partsPoints (partEdge (pushHom r)) T.path T.path_toOperation ≫ _ = _) (op ⦋1⦌)) _).trans
        h₂.symm

end MoveTriangles

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {q : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), q.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (q ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (q ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a))

/-- The prestack in groupoids of the objects over the operation of a part. -/
abbrev opFibre {σ : ComposableArrows O 1} (x : SubOperation π σ) : ClassicalPrestack k :=
  operationFibre q hlift hfac ((SubOperation.toOperation σ).obj x)

/-- The transport of objects to the end of an output. -/
abbrev opTransport {σ : ComposableArrows O 1} (r : Fin (π.obj (σ.obj 1)).card) :
    (opFibre hlift hfac (startPart r)).toBasedCategory ⥤ᵇ
      (opFibre hlift hfac (endPart r)).toBasedCategory :=
  operationTransport q hlift hfac ((SubOperation.toOperation σ).map (pushHom r))

/-- The point of the space under a dg point of the fibre over an operation. -/
abbrev fibrePoint (ρ : Operation π) {d : SimplexCategoryᵒᵖ}
    (x : (Prestack.dgPoints (operationFibre q hlift hfac ρ).deRham : SSet.{u + 1}).obj d) :
    (pullback a (toAnimated k)).obj d :=
  (pullback.snd _ (pullback.fst a (toAnimated k) ≫ ω) :
      operationPoints (pullback.fst a (toAnimated k) ≫ ω) ρ ⟶ _).app d
    ((Hecke.fibreSpaceIso hlift hfac hc hW ρ).hom.app d x)

omit [CharZero k] in
/-- The chains of objects of the point are those of the dg point. -/
theorem chains_fibrePoint (ρ : Operation π) {d : SimplexCategoryᵒᵖ}
    (x : (Prestack.dgPoints (operationFibre q hlift hfac ρ).deRham : SSet.{u + 1}).obj d) :
    c.app d ((pullback.fst a (toAnimated k)).app d (fibrePoint hlift hfac hc hW ρ x)) =
      (nerveMap (Functor.Fiber.fiberInclusion (p := q ⋙ CategoryTheory.Prod.fst _ _)
          (S := ρ))).app d
        ((ClassicalPrestack.classicalPoints (operationFibre q hlift hfac ρ)).app d x) := by
  have h : (Hecke.fibreSpaceIso hlift hfac hc hW ρ).hom ≫ pullback.snd _ _ ≫
      pullback.fst a (toAnimated k) ≫ c =
      ((Prestack.dgPoints (operationFibre q hlift hfac ρ).deRham).ι ≫ fst _ _) ≫
        fibreChains hlift hfac ρ := by
    rw [← operationDGPointsForget_snd_assoc,
      reassoc_of% fibreSpaceIso_hom_forget hlift @hfac hc hW ρ, Category.assoc]
    exact congrArg ((Prestack.dgPoints (operationFibre q hlift hfac ρ).deRham).ι ≫ ·)
      (congrArg (fst _ _ ≫ ·) (operationFibreIso_hom_chains hlift @hfac hc hW ρ))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) x

omit [CharZero k] in
/-- The algebras of the point are those of the dg point. -/
theorem algebra_fibrePoint (ρ : Operation π) {d : SimplexCategoryᵒᵖ}
    (x : (Prestack.dgPoints (operationFibre q hlift hfac ρ).deRham : SSet.{u + 1}).obj d) :
    (pullback.snd a (toAnimated k)).app d (fibrePoint hlift hfac hc hW ρ x) =
      (Prestack.dgPoints.algebra _).app d x :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (Hecke.fibreSpaceIso_hom_base hlift @hfac hc hW ρ) d) x

/-- The value of a sheaf pulled back from the value at a part is the section at the points over
the part. -/
theorem app_qcohFamily_of_eq_partValue {σ : ComposableArrows O 1} {W' : SSet.{u + 1}}
    {ω' : W' ⟶ nerve (Operation π)} {β : W' ⟶ DGAlgebra k}
    {s : partPoints ω' σ ⟶ moduleFamily k}
    (hs : IsCorrespondenceSection ω' β (moduleFamilyProj k) σ s) {x : SubOperation π σ}
    {Y : Prestack k} {f : (Prestack.dgPoints Y : SSet.{u + 1}) ⟶ partSpace ω' x}
    (hf : f ≫ partSpace.base ω' β x = Prestack.dgPoints.algebra Y)
    (n : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (hn : n.1 = (sectionsPullback (moduleFamilyProj k) f hf).app _
      (SSet.yonedaEquiv (partValue x hs)))
    (e : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋1⦌) {P : (partPoints ω' σ) _⦋1⦌}
    (hP₁ : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω').app _ P =
      ComposableArrows.mk₁ (𝟙 x))
    (hP₂ : (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω').app _ P =
      (pullback.snd _ ω').app _ (f.app _ e)) :
    (Prestack.qcohFamily Y).app _ (e, (Prestack.QCoh Y : SSet.{u + 1}).σ 0 n) = s.app _ P := by
  refine (sectionFamily_app_degenerate _ _ _ e n).trans ?_
  rw [hn]
  exact familiesMap_sectionsPullback_partValue hs f hf e hP₁ hP₂

omit [CharZero k] in
/-- The algebra at a point of an edge over a constant algebra. -/
theorem algebra_of_edge {B : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {w : (pullback a (toAnimated k)) _⦋1⦌}
    (hw : (pullback.snd a (toAnimated k)).app _ w = (DGAlgebra k).σ 0 (algebraVertex B))
    (i : Fin 2) : (pullback.snd a (toAnimated k)).app _ ((pullback a (toAnimated k)).δ i w) =
      algebraVertex B := by
  rw [SSet.δ_naturality_apply, hw]
  fin_cases i
  · exact SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _
  · exact SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _

omit [CharZero k] in
/-- A morphism of classical points over the identity of the algebras is an edge of dg points over
one algebra. -/
theorem exists_classicalEdge {Y : ClassicalPrestack k}
    {x y : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌} {b : Y.obj}
    {B : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hx : (ClassicalPrestack.classicalPoints Y).app _ x = ComposableArrows.mk₀ b)
    (hxa : (Prestack.dgPoints.algebra Y.deRham).app _ x = algebraVertex B)
    (hya : (Prestack.dgPoints.algebra Y.deRham).app _ y = algebraVertex B)
    (θ : b ⟶ ClassicalPrestack.classicalPointAt y)
    (h : Y.p.obj b = Y.p.obj (ClassicalPrestack.classicalPointAt y))
    (hθ : Y.p.map θ = eqToHom h) :
    ∃ e : SSet.Edge x y, (ClassicalPrestack.classicalPoints Y).app _ e.edge =
        ComposableArrows.mk₁ θ ∧
      (Prestack.dgPoints.algebra Y.deRham).app _ e.edge = (DGAlgebra k).σ 0 (algebraVertex B) := by
  have hy' := ClassicalPrestack.obj_classicalPointAt hya
  obtain ⟨e, he₁, he₂⟩ := exists_app_of_isPullback (ClassicalPrestack.isPullback_classicalPoints Y)
    (Δ := op ⦋1⦌) (ComposableArrows.mk₁ θ) ((DGAlgebra k).σ 0 (algebraVertex B)) (by
      refine Eq.trans ?_ (((SSet.σ_naturality_apply (ClosedSupport.dgReducedPiZero k) 0 _).trans
        ((congrArg ((nerve (CommAlgCat.{u} k)).σ 0) (nerveEquiv.symm_apply_apply _).symm).trans
          (nerve.σ₀_mk₀_eq _)))).symm
      refine ComposableArrows.ext₁ (h.trans hy') hy' (hθ.trans ?_)
      exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm)
  refine ⟨SSet.Edge.mk e ?_ ?_, he₁, he₂⟩
  · refine app_ext_of_isPullback (ClassicalPrestack.isPullback_classicalPoints Y) ?_ ?_
    · rw [SSet.δ_naturality_apply, he₁, hx]
      exact ComposableArrows.ext₀ rfl
    · rw [SSet.δ_naturality_apply, he₂, hxa]
      exact SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _
  · refine app_ext_of_isPullback (ClassicalPrestack.isPullback_classicalPoints Y) ?_ ?_
    · rw [SSet.δ_naturality_apply, he₁]
      refine Eq.trans ?_ (nerveEquiv.symm_apply_apply _)
      exact ComposableArrows.ext₀ rfl
    · rw [SSet.δ_naturality_apply, he₂, hya]
      exact SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _

variable {σ : ComposableArrows O 1} {r : Fin (π.obj (σ.obj 1)).card}
  {v : (Prestack.dgPoints (opFibre hlift hfac (startPart r)).deRham : SSet.{u + 1}) _⦋0⦌}
  {yb : (Prestack.dgPoints (opFibre hlift hfac (endPart r)).deRham : SSet.{u + 1}) _⦋0⦌}
  {B : {R : CommDGAlgCat.{u} k // IsSemifree R}}

omit [CharZero k] in
/-- **The edge of dg points of the end under an edge of the space over a map of operations**: with
the map to the image of its start it composes to the chain of the edge. -/
theorem exists_pointEdge {w : (pullback a (toAnimated k)) _⦋1⦌}
    (hw : (pullback.snd a (toAnimated k)).app _ w = (DGAlgebra k).σ 0 (algebraVertex B))
    (hv : (pullback a (toAnimated k)).δ 1 w = fibrePoint hlift hfac hc hW _ v)
    (hy : (pullback a (toAnimated k)).δ 0 w = fibrePoint hlift hfac hc hW _ yb)
    (hwσ : (pullback.fst a (toAnimated k) ≫ ω).app _ w =
      ComposableArrows.mk₁ ((SubOperation.toOperation σ).map (pushHom r))) :
    ∃ (θe : (opTransport hlift hfac r).obj (ClassicalPrestack.classicalPointAt v) ⟶
        ClassicalPrestack.classicalPointAt yb)
      (e : SSet.Edge ((Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
        (opTransport hlift hfac r))).app _ v) yb),
      (ClassicalPrestack.classicalPoints _).app _ e.edge = ComposableArrows.mk₁ θe ∧
      (Prestack.dgPoints.algebra _).app _ e.edge = (DGAlgebra k).σ 0 (algebraVertex B) ∧
      c.app _ ((pullback.fst a (toAnimated k)).app _ w) = ComposableArrows.mk₁
        (transportHom q hlift ((SubOperation.toOperation σ).map (pushHom r))
          (ClassicalPrestack.classicalPointAt v) ≫ θe.1) := by
  let xv := ClassicalPrestack.classicalPointAt v
  let xy := ClassicalPrestack.classicalPointAt yb
  let f := (SubOperation.toOperation σ).map (pushHom r)
  let cw := c.app _ ((pullback.fst a (toAnimated k)).app _ w)
  have hend : ∀ (i : Fin 2) {ρ : Operation π}
      (p : (Prestack.dgPoints (operationFibre q hlift hfac ρ).deRham : SSet.{u + 1}) _⦋0⦌),
      (pullback a (toAnimated k)).δ i w = fibrePoint hlift hfac hc hW ρ p →
      (nerve C).δ i cw = nerveEquiv.symm (ClassicalPrestack.classicalPointAt p).1 := by
    intro i ρ p hp
    refine (SSet.δ_naturality_apply c i ((pullback.fst a (toAnimated k)).app _ w)).symm.trans ?_
    refine (congrArg (c.app _)
      (SSet.δ_naturality_apply (pullback.fst a (toAnimated k)) i w).symm).trans ?_
    refine (congrArg (fun z => c.app _ ((pullback.fst a (toAnimated k)).app _ z)) hp).trans
      ((chains_fibrePoint hlift @hfac hc hW ρ p).trans ?_)
    exact ComposableArrows.ext₀ rfl
  obtain ⟨g, hg⟩ := exists_eq_mk₁ cw
    (show cw.obj 0 = xv.1 from congrArg (fun F : ComposableArrows C 0 => F.obj 0) (hend 1 v hv))
    (show cw.obj 1 = xy.1 from congrArg (fun F : ComposableArrows C 0 => F.obj 0) (hend 0 yb hy))
  have hcω : c ≫ smallNerveMap (q ⋙ CategoryTheory.Prod.fst _ _) = ω := by
    simpa using congrArg (· ≫ fst _ _) hc.w
  have hω : cw ⋙ q ⋙ CategoryTheory.Prod.fst _ _ = ComposableArrows.mk₁ f :=
    (congrArg (fun m => m.app (op ⦋1⦌) ((pullback.fst a (toAnimated k)).app _ w)) hcω).trans hwσ
  have hred : cw ⋙ q ⋙ CategoryTheory.Prod.snd _ _ = ComposableArrows.mk₁
      (𝟙 (nerveEquiv ((ClosedSupport.dgReducedPiZero k).app _ (algebraVertex B)))) := by
    refine ((app_chains_snd hc w).trans
      (congrArg ((ClosedSupport.dgReducedPiZero k).app _) hw)).trans ?_
    refine (SSet.σ_naturality_apply (ClosedSupport.dgReducedPiZero k) 0 (algebraVertex B)).trans ?_
    exact (congrArg ((nerve (CommAlgCat.{u} k)).σ 0) (nerveEquiv.symm_apply_apply _).symm).trans
      (nerve.σ₀_mk₀_eq _)
  rw [hg] at hω hred
  obtain ⟨h₁, h₂, hgω⟩ := map_eq_of_mk₁_comp (q ⋙ CategoryTheory.Prod.fst _ _) g hω
  obtain ⟨h₃, h₄, hgr⟩ := map_eq_of_mk₁_comp (q ⋙ CategoryTheory.Prod.snd _ _) g hred
  have hA := transportObj_snd q hlift f xv
  obtain ⟨χ, ⟨hχ, hgχ⟩, -⟩ := hfac (transportHom q hlift f xv) g
    (Prod.mkHom (eqToHom ((transportObj q hlift f xv).2.trans xy.2.symm))
      (eqToHom (hA.symm.trans (h₃.trans h₄)))) (by
        refine (congrArg (· ≫ _) (map_transportHom q hlift f xv)).trans ?_
        refine Prod.ext ?_ ?_
        · exact (by simp : _ = eqToHom h₁ ≫ f ≫ eqToHom h₂).trans hgω.symm
        · refine Eq.trans ?_ hgr.symm
          simp
          exact (eqToHom_trans _ _).symm)
  let θe : (opTransport hlift hfac r).obj xv ⟶ xy :=
    ⟨χ, IsHomLift.of_fac' _ _ _ (transportObj q hlift f xv).2 xy.2
      ((congrArg Prod.fst hχ).trans (by simp; exact (eqToHom_trans _ _).symm))⟩
  have hθ : (opFibre hlift hfac (endPart r)).p.map θe =
      eqToHom ((hA.symm.trans h₃).trans h₄) := congrArg Prod.snd hχ
  have hvB : (Prestack.dgPoints.algebra _).app _ v = algebraVertex B :=
    (algebra_fibrePoint hlift @hfac hc hW _ v).symm.trans
      ((congrArg _ hv).symm.trans (algebra_of_edge hw 1))
  have hsrc : (ClassicalPrestack.classicalPoints (opFibre hlift hfac (endPart r))).app _
      ((Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (opTransport hlift hfac r))).app _ v) =
        ComposableArrows.mk₀ ((opTransport hlift hfac r).obj xv) := by
    refine (congrArg (fun m => m.app (op ⦋0⦌) v)
      (ClassicalPrestack.dgPointsMap_classicalPoints (opTransport hlift hfac r))).trans ?_
    exact ComposableArrows.ext₀ rfl
  have hsrcB : (Prestack.dgPoints.algebra _).app _ ((Prestack.dgPointsMap
      (ClassicalPrestack.deRhamMap (opTransport hlift hfac r))).app _ v) = algebraVertex B :=
    (congrArg (fun m => m.app (op ⦋0⦌) v) (Prestack.dgPointsMap_algebra
      (ClassicalPrestack.deRhamMap (opTransport hlift hfac r)))).trans hvB
  have hyB : (Prestack.dgPoints.algebra _).app _ yb = algebraVertex B :=
    (algebra_fibrePoint hlift @hfac hc hW _ yb).symm.trans
      ((congrArg _ hy).symm.trans (algebra_of_edge hw 0))
  obtain ⟨e, he₁, he₂⟩ := exists_classicalEdge hsrc hsrcB hyB θe
    ((hA.symm.trans h₃).trans h₄) hθ
  exact ⟨θe, e, he₁, he₂, hg.trans (congrArg ComposableArrows.mk₁ hgχ.symm)⟩

/-- The value of a sheaf at a point is its family there. -/
theorem valueVertexAt_eq_qcohFamily {Y : Prestack k} {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra Y).app _ y = algebraVertex B)
    (n : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    valueVertexAt hy n = (Prestack.qcohFamily Y).app _ (y, n) := by
  refine (congrArg (fun m : (Prestack.QCoh Y : SSet.{u + 1}) ⟶ moduleFamily k => m.app (op ⦋0⦌) n)
    (Prestack.pointValue_incl hy)).trans
      (congrArg ((Prestack.qcohFamily Y).app _) (Prod.ext ?_ rfl))
  exact (congrArg (fun r : ⦋0⦌ ⟶ ⦋0⦌ => (Prestack.dgPoints Y : SSet.{u + 1}).map r.op y)
    (Subsingleton.elim _ (𝟙 _))).trans
      (Functor.map_id_apply (Prestack.dgPoints Y : SSet.{u + 1}) _ _)

omit [CharZero k] in
/-- The operations of the edge of a dg point are constant. -/
theorem operations_fibrePoint_edge (ρ : Operation π)
    (e : (Prestack.dgPoints (operationFibre q hlift hfac ρ).deRham : SSet.{u + 1}) _⦋1⦌) :
    (pullback.fst a (toAnimated k) ≫ ω).app _ (fibrePoint hlift hfac hc hW ρ e) =
      ComposableArrows.mk₁ (𝟙 ρ) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := (SSet.const (nerveEquiv.symm ρ) : Δ[0] ⟶ nerve (Operation π)))
    (g := pullback.fst a (toAnimated k) ≫ ω)) (op ⦋1⦌))
    ((Hecke.fibreSpaceIso hlift hfac hc hW ρ).hom.app _ e)).symm.trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

omit [CharZero k] in
/-- Points of the space over an operation are dg points of its fibre. -/
theorem exists_fibrePoint (ρ : Operation π) (b : (pullback a (toAnimated k)) _⦋0⦌)
    (hb : (pullback.fst a (toAnimated k) ≫ ω).app _ b = ComposableArrows.mk₀ ρ) :
    ∃ v, fibrePoint hlift hfac hc hW ρ v = b := by
  obtain ⟨z, -, hz⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
    (SSet.const (nerveEquiv.symm ρ) : Δ[0] ⟶ nerve (Operation π))
    (pullback.fst a (toAnimated k) ≫ ω)) (Δ := op ⦋0⦌) (SSet.yonedaEquiv (𝟙 _)) b
    ((ComposableArrows.ext₀ rfl).trans hb.symm)
  have key : ∀ {X Y : SSet.{u + 1}} (e : X ≅ Y) (z : Y _⦋0⦌), e.hom.app _ (e.inv.app _ z) = z :=
    fun e z => ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) z
  refine ⟨(Hecke.fibreSpaceIso hlift hfac hc hW ρ).inv.app _ z, Eq.trans ?_ hz⟩
  exact congrArg ((pullback.snd _ (pullback.fst a (toAnimated k) ≫ ω)).app _)
    (key (Hecke.fibreSpaceIso hlift hfac hc hW ρ) z)

variable {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ s)

omit [CharZero k] in
/-- **An edge of dg points of the end and the two triangles** under the move at a point and a
restriction to the end. -/
theorem exists_pointTriangles
    (T : PartTransport (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
      (pushHom r))
    (hT : (Hecke.fibreSpaceIso hlift hfac hc hW _).hom ≫ T.target =
      Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (opTransport hlift hfac r)) ≫
        (Hecke.fibreSpaceIso hlift hfac hc hW _).hom)
    (hTc : ∀ v : (Prestack.dgPoints (opFibre hlift hfac (startPart r)).deRham : SSet.{u + 1}) _⦋0⦌,
      c.app _ ((pullback.fst a (toAnimated k)).app _ (T.path.app _
        (((partSpace _ (startPart r)).σ 0 ((Hecke.fibreSpaceIso hlift hfac hc hW _).hom.app _ v),
          SSet.yonedaEquiv (𝟙 Δ[1])) : (partSpace _ (startPart r) ⊗ Δ[1]) _⦋1⦌))) =
        ComposableArrows.mk₁ (transportHom q hlift ((SubOperation.toOperation σ).map (pushHom r))
          (ClassicalPrestack.classicalPointAt v)))
    (hv : (Prestack.dgPoints.algebra _).app _ v = algebraVertex B)
    {b y : (pullback a (toAnimated k)) _⦋0⦌}
    (hvb : fibrePoint hlift hfac hc hW _ v = b) (hyy : fibrePoint hlift hfac hc hW _ yb = y)
    (hb : (pullback.fst a (toAnimated k) ≫ ω).app _ b =
      ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj (startPart r)))
    (hy : (pullback.fst a (toAnimated k) ≫ ω).app _ y =
      ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj (endPart r)))
    {w : (pullback a (toAnimated k)) _⦋1⦌}
    (hw : (pullback.snd a (toAnimated k)).app _ w = (DGAlgebra k).σ 0 (algebraVertex B))
    (R₀ : SSet.Edge (pointOf (raisedPart r) b hb).point (pointOf (endPart r) y hy).point)
    (hRw : (pullback.snd (nerveMap (SubOperation.toOperation σ))
      (pullback.fst a (toAnimated k) ≫ ω)).app _ R₀.edge = w) :
    ∃ (e : SSet.Edge ((Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
        (opTransport hlift hfac r))).app _ v) yb),
      (Prestack.dgPoints.algebra _).app _ e.edge = (DGAlgebra k).σ 0 (algebraVertex B) ∧
      (∀ θe : (opTransport hlift hfac r).obj (ClassicalPrestack.classicalPointAt v) ⟶
          ClassicalPrestack.classicalPointAt yb,
        (ClassicalPrestack.classicalPoints _).app _ e.edge = ComposableArrows.mk₁ θe →
          c.app _ ((pullback.fst a (toAnimated k)).app _ w) = ComposableArrows.mk₁
            (transportHom q hlift ((SubOperation.toOperation σ).map (pushHom r))
              (ClassicalPrestack.classicalPointAt v) ≫ θe.1)) ∧
      ∃ (Q : PartPoint (pullback.fst a (toAnimated k) ≫ ω) σ (endPart r))
        (h : SSet.Edge (pointOf (startPart r) b hb).point Q.point)
        (E : SSet.Edge Q.point (pointOf (endPart r) y hy).point)
        (L : SSet.Edge (pointOf (startPart r) b hb).point (pointOf (endPart r) y hy).point),
        (pullback.fst (nerveMap (SubOperation.toOperation σ))
          (pullback.fst a (toAnimated k) ≫ ω)).app _ h.edge =
            ComposableArrows.mk₁ (pushHom r) ∧
        (pullback.snd (nerveMap (SubOperation.toOperation σ))
          (pullback.fst a (toAnimated k) ≫ ω)).app _ h.edge = T.path.app _
            (((partSpace _ (startPart r)).σ 0
                ((Hecke.fibreSpaceIso hlift hfac hc hW _).hom.app _ v),
              SSet.yonedaEquiv (𝟙 Δ[1])) : (partSpace _ (startPart r) ⊗ Δ[1]) _⦋1⦌) ∧
        (pullback.fst (nerveMap (SubOperation.toOperation σ))
          (pullback.fst a (toAnimated k) ≫ ω)).app _ E.edge =
            ComposableArrows.mk₁ (𝟙 (endPart r)) ∧
        (pullback.snd (nerveMap (SubOperation.toOperation σ))
          (pullback.fst a (toAnimated k) ≫ ω)).app _ E.edge = fibrePoint hlift hfac hc hW _ e.edge ∧
        Nonempty (SSet.Edge.CompStruct
          (moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r b hb) R₀ L) ∧
        Nonempty (SSet.Edge.CompStruct h E L) := by
  obtain ⟨hfst, hw₁, hw₀, hwσ⟩ := restriction_data R₀ hRw
  obtain ⟨θe, e, heθ, heB, hewc⟩ := exists_pointEdge hlift @hfac hc hW hw (hw₁.trans hvb.symm)
    (hw₀.trans hyy.symm) hwσ
  let φv := (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
    (opTransport hlift hfac r))).app _ v
  let z := (Hecke.fibreSpaceIso hlift hfac hc hW _).hom.app _ v
  obtain ⟨hTσ, hTa, hT₁, hT₀⟩ := transportPath_data T z rfl
  have hzB : (pullback.snd a (toAnimated k)).app _ ((pullback.snd _ _ :
      partSpace (pullback.fst a (toAnimated k) ≫ ω) (startPart r) ⟶ _).app _ z) = algebraVertex B :=
    (algebra_fibrePoint hlift @hfac hc hW _ v).trans hv
  rw [hzB] at hTa
  let ω' := pullback.fst a (toAnimated k) ≫ ω
  let wT : (pullback a (toAnimated k)) _⦋1⦌ := T.path.app _
    (((partSpace ω' (startPart r)).σ 0 z, SSet.yonedaEquiv (𝟙 Δ[1])) :
      (partSpace ω' (startPart r) ⊗ Δ[1]) _⦋1⦌)
  let y₁ : (pullback a (toAnimated k)) _⦋0⦌ :=
    fibrePoint hlift hfac hc hW ((SubOperation.toOperation σ).obj (endPart r)) φv
  let eW : (pullback a (toAnimated k)) _⦋1⦌ :=
    fibrePoint hlift hfac hc hW ((SubOperation.toOperation σ).obj (endPart r)) e.edge
  have hT₁' : (pullback a (toAnimated k)).δ 1 wT = b := hT₁.trans hvb
  have hT₀' : (pullback a (toAnimated k)).δ 0 wT = y₁ := by
    refine hT₀.trans (congrArg ((pullback.snd _ ω' : partSpace ω' (endPart r) ⟶ _).app _) ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hT (op ⦋0⦌)) v
  have hy₁σ : ω'.app _ y₁ = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj (endPart r)) :=
    app_snd_partSpace (endPart r) ((Hecke.fibreSpaceIso hlift hfac hc hW _).hom.app _ φv)
  have he₁ : (pullback a (toAnimated k)).δ 1 eW = y₁ :=
    (SSet.δ_naturality_apply ((Hecke.fibreSpaceIso hlift hfac hc hW _).hom ≫
      pullback.snd _ ω') 1 e.edge).symm.trans
      (congrArg (fun u => fibrePoint hlift hfac hc hW _ u) e.src_eq)
  have he₀ : (pullback a (toAnimated k)).δ 0 eW = y :=
    ((SSet.δ_naturality_apply ((Hecke.fibreSpaceIso hlift hfac hc hW _).hom ≫
      pullback.snd _ ω') 0 e.edge).symm.trans
      (congrArg (fun u => fibrePoint hlift hfac hc hW _ u) e.tgt_eq)).trans hyy
  have heσ : ω'.app _ eW =
      ComposableArrows.mk₁ (𝟙 ((SubOperation.toOperation σ).obj (endPart r))) :=
    operations_fibrePoint_edge hlift @hfac hc hW _ e.edge
  have hec : c.app _ ((pullback.fst a (toAnimated k)).app _
      (fibrePoint hlift hfac hc hW _ e.edge)) = ComposableArrows.mk₁ θe.1 :=
    (chains_fibrePoint hlift @hfac hc hW _ e.edge).trans ((congrArg _ heθ).trans
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))
  let τ := transportHom q hlift ((SubOperation.toOperation σ).map (pushHom r))
    (ClassicalPrestack.classicalPointAt v)
  obtain ⟨t, ht₂, ht₀, ht₁⟩ := exists_triangle_of_chains hc Hecke.nerve_triangle_ext hTa
    ((algebra_fibrePoint hlift @hfac hc hW _ e.edge).trans heB) hw
    (ComposableArrows.mk₂ τ θe.1) ((nerve.δ₂_mk₂_eq τ θe.1).trans (hTc v).symm)
    ((nerve.δ₀_mk₂_eq τ θe.1).trans hec.symm) ((nerve.δ₁_mk₂_eq τ θe.1).trans hewc.symm)
  obtain ⟨h, E, L, hL⟩ := exists_moveTriangles (ω := ω') (b := b)
    (y := y) (y₁ := y₁) (w := w) (w₂ := wT) (w₀ := eW) hy₁σ R₀ hRw hTσ hT₁' hT₀' heσ he₁ he₀
    ht₂ ht₀ ht₁
  refine ⟨e, heB, fun θe' hθe' => ?_, pointOf (endPart r) y₁ hy₁σ, h, E, L, hL⟩
  rw [(eq_of_heq (Functor.hcongr_hom (hθe'.symm.trans heθ)
    (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)) : θe' = θe)]
  exact hewc

include hs in
/-- **The move at a point and the restriction to the end, on classes**: along an edge of dg points
with the given chain they are a tensor product on homology followed by the value of the universal
map of sheaves and by the transport of the sheaf at the end. -/
theorem exists_moveFactor
    (T : PartTransport (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
      (pushHom r))
    (hT : (Hecke.fibreSpaceIso hlift hfac hc hW _).hom ≫ T.target =
      Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (opTransport hlift hfac r)) ≫
        (Hecke.fibreSpaceIso hlift hfac hc hW _).hom)
    (hTc : ∀ v : (Prestack.dgPoints (opFibre hlift hfac (startPart r)).deRham : SSet.{u + 1}) _⦋0⦌,
      c.app _ ((pullback.fst a (toAnimated k)).app _ (T.path.app _
        (((partSpace _ (startPart r)).σ 0 ((Hecke.fibreSpaceIso hlift hfac hc hW _).hom.app _ v),
          SSet.yonedaEquiv (𝟙 Δ[1])) : (partSpace _ (startPart r) ⊗ Δ[1]) _⦋1⦌))) =
        ComposableArrows.mk₁ (transportHom q hlift ((SubOperation.toOperation σ).map (pushHom r))
          (ClassicalPrestack.classicalPointAt v)))
    {x : (Prestack.QCohTensor (opFibre hlift hfac (startPart r)).deRham : SSet.{u + 1}) _⦋0⦌}
    {m : (Prestack.QCoh (opFibre hlift hfac (startPart r)).deRham : SSet.{u + 1}) _⦋0⦌}
    {n : (Prestack.QCoh (opFibre hlift hfac (endPart r)).deRham : SSet.{u + 1}) _⦋0⦌}
    {θ : SSet.Edge x m.1}
    {d : SSet.Edge m ((Prestack.underlyingPullback
      (ClassicalPrestack.deRhamMap (opTransport hlift hfac r))).app _ n)}
    {g : SSet.Edge x ((Prestack.pullback (ClassicalPrestack.deRhamMap
      (opTransport hlift hfac r))).app _ n.1)}
    (hn : n.1 = (sectionsPullback (moduleFamilyProj k)
      (Hecke.fibreSpaceIso hlift hfac hc hW _).hom
      (Hecke.fibreSpaceIso_hom_base hlift hfac hc hW _)).app _
        (SSet.yonedaEquiv (partValue (endPart r) hs)))
    (hg : g.edge = (sectionsPullback (moduleFamilyProj k)
      (Hecke.fibreSpaceIso hlift hfac hc hW _).hom
      (Hecke.fibreSpaceIso_hom_base hlift hfac hc hW _)).app _ (T.valueEdge hs).edge)
    (hθ : IsCoCartesianEdge (Prestack.qcohProj _) θ.edge)
    (S : SSet.Edge.CompStruct θ (d.map (Subfunctor.ι _)) g)
    (hB : IsFieldAlgebra B)
    (hv : (Prestack.dgPoints.algebra _).app _ v = algebraVertex B)
    (hyb : (Prestack.dgPoints.algebra _).app _ yb = algebraVertex B)
    {b y : (pullback a (toAnimated k)) _⦋0⦌}
    (hvb : fibrePoint hlift hfac hc hW _ v = b) (hyy : fibrePoint hlift hfac hc hW _ yb = y)
    (hb : (pullback.fst a (toAnimated k) ≫ ω).app _ b =
      ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj (startPart r)))
    (hy : (pullback.fst a (toAnimated k) ≫ ω).app _ y =
      ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj (endPart r)))
    {w : (pullback a (toAnimated k)) _⦋1⦌}
    (hw : (pullback.snd a (toAnimated k)).app _ w = (DGAlgebra k).σ 0 (algebraVertex B))
    (R₀ : SSet.Edge (pointOf (raisedPart r) b hb).point (pointOf (endPart r) y hy).point)
    (hRw : (pullback.snd (nerveMap (SubOperation.toOperation σ))
      (pullback.fst a (toAnimated k) ≫ ω)).app _ R₀.edge = w) :
    (pullback.fst (nerveMap (SubOperation.toOperation σ))
        (pullback.fst a (toAnimated k) ≫ ω)).app _ R₀.edge = ComposableArrows.mk₁ (endHom r) ∧
    s.app _ (pointOf (endPart r) y hy).point = valueVertexAt hyb n ∧
    ∃ (e : SSet.Edge ((Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
        (opTransport hlift hfac r))).app _ v) yb),
      (Prestack.dgPoints.algebra _).app _ e.edge = (DGAlgebra k).σ 0 (algebraVertex B) ∧
      (∀ θe : (opTransport hlift hfac r).obj (ClassicalPrestack.classicalPointAt v) ⟶
          ClassicalPrestack.classicalPointAt yb,
        (ClassicalPrestack.classicalPoints _).app _ e.edge = ComposableArrows.mk₁ θe →
          c.app _ ((pullback.fst a (toAnimated k)).app _ w) = ComposableArrows.mk₁
            (transportHom q hlift ((SubOperation.toOperation σ).map (pushHom r))
              (ClassicalPrestack.classicalPointAt v) ≫ θe.1)) ∧
      ∃ Te : SSet.Edge (valueVertexAt hv ((Prestack.underlyingPullback
          (ClassicalPrestack.deRhamMap (opTransport hlift hfac r))).app _ n))
          (valueVertexAt hyb n),
        Te.edge = (Prestack.qcohFamily (opFibre hlift hfac (endPart r)).deRham).app _
          (e.edge, (Prestack.QCoh (opFibre hlift hfac (endPart r)).deRham : SSet.{u + 1}).σ 0 n) ∧
        ∃ Θ : SSet.Edge (s.app _ (pointOf (startPart r) b hb).point) (valueVertexAt hv m),
          IsField (vertexTuple (s.app _ (pointOf (startPart r) b hb).point)).alg.zeroHomology ∧
          (∀ p, (fibre (levelEdgeMap Θ).indexHom p).Nonempty →
            IsHomologyTensor (levelEdgeMap Θ) p) ∧
          ∀ (R : SSet.Edge (s.app _ (pointOf (raisedPart r) b hb).point) (valueVertexAt hyb n)),
            R.edge = (R₀.map s).edge →
            ∀ {j p i l} (hR : fibre (levelEdgeMap R).indexHom l = {j})
              (hTe : fibre (levelEdgeMap Te).indexHom l = {i})
              (hD : fibre (levelEdgeMap (valueEdgeAt hv d)).indexHom i = {p}),
              fibre (levelEdgeMap Θ).indexHom p = fibre (levelEdgeMap ((moveEdge (le_refl 0)
                (Fin.zero_le 1) (le_refl 1) r b hb).map s)).indexHom j ∧
              ∀ {e : Fin (vertexTuple (s.app _ (pointOf (startPart r) b hb).point)).index.card → ℤ}
                (ξ : ∀ z, ((vertexTuple (s.app _ (pointOf (startPart r) b hb).point)).obj
                  z).homology (e z)),
                (⟨_, unaryClass (levelEdgeMap R) l hR _ (classValue (levelEdgeMap ((moveEdge
                    (le_refl 0) (Fin.zero_le 1) (le_refl 1) r b hb).map s)) j ξ)⟩ :
                    Σ n', ((vertexTuple (valueVertexAt hyb n)).obj l).homology n') =
                  ⟨_, unaryClass (levelEdgeMap Te) l hTe _
                    (unaryClass (levelEdgeMap (valueEdgeAt hv d)) i hD _
                      (classValue (levelEdgeMap Θ) p ξ))⟩ := by
  obtain ⟨e, heB, hec, Q, h, E, L, hh, hhw, hE, hEw, ⟨S₁⟩, ⟨S₂⟩⟩ :=
    exists_pointTriangles hlift @hfac hc hW T hT hTc hv hvb hyy hb hy hw R₀ hRw
  have hfst := (restriction_data R₀ hRw).1
  let ev := coCartesianSectionsEval (moduleFamilyProj k)
    (Prestack.dgPoints.algebra (opFibre hlift hfac (startPart r)).deRham ▷ NFin.{u + 1}) v
  have hgh : (g.map ev).edge = (h.map s).edge :=
    (congrArg (ev.app _) hg).trans (evalEdge_valueEdge_eq hs T _
      (Hecke.fibreSpaceIso_hom_base hlift @hfac hc hW _) v h hh hhw)
  have hDd : (valueEdgeAt hv d).edge = ((d.map (Subfunctor.ι _)).map ev).edge :=
    valueEdgeAt_eq_eval hv d
  have htgt : s.app _ Q.point = valueVertexAt hv
      ((Prestack.underlyingPullback
        (ClassicalPrestack.deRhamMap (opTransport hlift hfac r))).app _ n) :=
    (h.map s).tgt_eq.symm.trans ((congrArg _ hgh.symm).trans ((g.map ev).tgt_eq.trans
      (((d.map (Subfunctor.ι _)).map ev).tgt_eq.symm.trans ((congrArg _ hDd.symm).trans
        (valueEdgeAt hv d).tgt_eq))))
  have hEq : (Prestack.qcohFamily (opFibre hlift hfac (endPart r)).deRham).app _
      (e.edge, (Prestack.QCoh (opFibre hlift hfac (endPart r)).deRham : SSet.{u + 1}).σ 0 n) =
        (E.map s).edge :=
    app_qcohFamily_of_eq_partValue hs (Hecke.fibreSpaceIso_hom_base hlift @hfac hc hW _) n hn e.edge
      hE hEw
  have hyn : s.app _ (pointOf (endPart r) y hy).point = valueVertexAt hyb n := by
    refine (E.map s).tgt_eq.symm.trans ((congrArg _ hEq.symm).trans ?_)
    refine (SSet.δ_naturality_apply (Prestack.qcohFamily _) 0 _).symm.trans ?_
    refine Eq.trans (congrArg ((Prestack.qcohFamily _).app _) ?_)
      (valueVertexAt_eq_qcohFamily hyb n).symm
    exact Prod.ext e.tgt_eq (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) n)
  let G : SSet.Edge (s.app _ (pointOf (startPart r) b hb).point) (valueVertexAt hv
      ((Prestack.underlyingPullback
        (ClassicalPrestack.deRhamMap (opTransport hlift hfac r))).app _ n)) :=
    SSet.Edge.mk (h.map s).edge (h.map s).src_eq ((h.map s).tgt_eq.trans htgt)
  let L' : SSet.Edge (s.app _ (pointOf (startPart r) b hb).point) (valueVertexAt hyb n) :=
    SSet.Edge.mk (L.map s).edge (L.map s).src_eq ((L.map s).tgt_eq.trans hyn)
  let Te : SSet.Edge (valueVertexAt hv ((Prestack.underlyingPullback
      (ClassicalPrestack.deRhamMap (opTransport hlift hfac r))).app _ n)) (valueVertexAt hyb n) :=
    SSet.Edge.mk (E.map s).edge ((E.map s).src_eq.trans htgt) ((E.map s).tgt_eq.trans hyn)
  have hA : s.app _ (pointOf (startPart r) b hb).point = ev.app _ x :=
    (h.map s).src_eq.symm.trans ((congrArg _ hgh.symm).trans (g.map ev).src_eq)
  let Θ : SSet.Edge (s.app _ (pointOf (startPart r) b hb).point) (valueVertexAt hv m) :=
    SSet.Edge.mk (θ.map ev).edge ((θ.map ev).src_eq.trans hA.symm)
      ((θ.map ev).tgt_eq.trans (((d.map (Subfunctor.ι _)).map ev).src_eq.symm.trans
        ((congrArg _ hDd.symm).trans (valueEdgeAt hv d).src_eq)))
  have hF : IsField (tupleOf (s.app _ (pointOf (startPart r) b hb).point)).alg.1.zeroHomology := by
    rw [hA, algebraVertex_inj (algebraVertex_tupleOf_eval (a := Prestack.dgPoints.algebra
      (opFibre hlift hfac (startPart r)).deRham) v x hv)]
    exact hB.1
  refine ⟨hfst, hyn, e, heB, hec, Te, hEq.symm, Θ,
    isField_zeroHomology_of_bijective ((constIncl _).app (op ⦋0⦌))
      DGModule.constIncl_zero_bijective hF,
    isHomologyTensor_ofEq (θ.map ev) Θ rfl fun l hl => isHomologyTensor_eval θ hθ v hv hB l hl,
    fun R hRe => ?_⟩
  intro j p i l hR hTe hD
  exact classValue_of_triangles (L := L') (G := G)
    (SSet.Edge.CompStruct.mk (S₁.map s).simplex (S₁.map s).d₂ ((S₁.map s).d₀.trans hRe.symm)
      (S₁.map s).d₁)
    (SSet.Edge.CompStruct.mk (S₂.map s).simplex (S₂.map s).d₂ (S₂.map s).d₀ (S₂.map s).d₁)
    (SSet.Edge.CompStruct.mk (S.map ev).simplex (S.map ev).d₂ ((S.map ev).d₀.trans hDd.symm)
      ((S.map ev).d₁.trans hgh))
    hR hTe hD

variable (F : nerve O ⟶ correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) = 𝟙 _)

include hc hW in
/-- **The moves of an operator at two points are jointly injective** in degrees of total `N` if,
at all dg points over them, the universal map of sheaves followed by the transports to a common
point of the end separates classes of degree `N`. -/
theorem restrictedMovesJointlyInjective_of_values
    (hu : IsUniversalValue (isCorrespondenceSection_sectionAt F hF σ) (pushHom r) (𝟙 _))
    (hr : ∃ i, positionMap π (σ.map (homOfLE (Fin.zero_le 1))) i = some r)
    (hB : IsFieldAlgebra B)
    (b b' y : (pullback a (toAnimated k)) _⦋0⦌) (w w' : (pullback a (toAnimated k)) _⦋1⦌)
    (hw : (pullback.snd a (toAnimated k)).app _ w = (DGAlgebra k).σ 0 (algebraVertex B))
    (hw' : (pullback.snd a (toAnimated k)).app _ w' = (DGAlgebra k).σ 0 (algebraVertex B))
    {N : ℤ}
    (H : ∀ (m : (Prestack.QCoh (opFibre hlift hfac (startPart r)).deRham : SSet.{u + 1}) _⦋0⦌)
      (n : (Prestack.QCoh (opFibre hlift hfac (endPart r)).deRham : SSet.{u + 1}) _⦋0⦌)
      (d : SSet.Edge m ((Prestack.underlyingPullback
        (ClassicalPrestack.deRhamMap (opTransport hlift hfac r))).app _ n))
      (x : (Prestack.QCohTensor (opFibre hlift hfac (startPart r)).deRham : SSet.{u + 1}) _⦋0⦌)
      (θ : SSet.Edge x m.1),
      x = (sectionsPullback (moduleFamilyProj k) (Hecke.fibreSpaceIso hlift hfac hc hW _).hom
          (Hecke.fibreSpaceIso_hom_base hlift hfac hc hW _)).app _
            (SSet.yonedaEquiv (partValue (startPart r)
              (isCorrespondenceSection_sectionAt F hF σ))) →
      IsCoCartesianEdge (Prestack.qcohProj _) θ.edge →
      (Prestack.qcohProj _).app _ θ.edge =
        ComposableArrows.mk₁ ((SubOperation.toFinPtd σ).map (pushHom r)) →
      (Prestack.sheafPullback (ClassicalPrestack.deRhamMap
        (opTransport hlift hfac r))).IsUniversalArrowTo
        (N := HomotopyCategory.mk n) (HomotopyCategory.homMk d.toTruncated) →
      ∀ (v v' : (Prestack.dgPoints (opFibre hlift hfac (startPart r)).deRham : SSet.{u + 1}) _⦋0⦌)
        (yb : (Prestack.dgPoints (opFibre hlift hfac (endPart r)).deRham : SSet.{u + 1}) _⦋0⦌)
        (e : SSet.Edge ((Prestack.dgPointsMap
          (ClassicalPrestack.deRhamMap (opTransport hlift hfac r))).app _ v) yb)
        (e' : SSet.Edge ((Prestack.dgPointsMap
          (ClassicalPrestack.deRhamMap (opTransport hlift hfac r))).app _ v') yb)
        (hv : (Prestack.dgPoints.algebra _).app _ v = algebraVertex B)
        (hv' : (Prestack.dgPoints.algebra _).app _ v' = algebraVertex B)
        (hyb : (Prestack.dgPoints.algebra _).app _ yb = algebraVertex B),
      (Prestack.dgPoints.algebra _).app _ e.edge = (DGAlgebra k).σ 0 (algebraVertex B) →
      (Prestack.dgPoints.algebra _).app _ e'.edge = (DGAlgebra k).σ 0 (algebraVertex B) →
      fibrePoint hlift hfac hc hW _ v = b → fibrePoint hlift hfac hc hW _ v' = b' →
      fibrePoint hlift hfac hc hW _ yb = y →
      (∀ θe : (opTransport hlift hfac r).obj (ClassicalPrestack.classicalPointAt v) ⟶
          ClassicalPrestack.classicalPointAt yb,
        (ClassicalPrestack.classicalPoints _).app _ e.edge = ComposableArrows.mk₁ θe →
          c.app _ ((pullback.fst a (toAnimated k)).app _ w) = ComposableArrows.mk₁
            (transportHom q hlift ((SubOperation.toOperation σ).map (pushHom r))
              (ClassicalPrestack.classicalPointAt v) ≫ θe.1)) →
      (∀ θe : (opTransport hlift hfac r).obj (ClassicalPrestack.classicalPointAt v') ⟶
          ClassicalPrestack.classicalPointAt yb,
        (ClassicalPrestack.classicalPoints _).app _ e'.edge = ComposableArrows.mk₁ θe →
          c.app _ ((pullback.fst a (toAnimated k)).app _ w') = ComposableArrows.mk₁
            (transportHom q hlift ((SubOperation.toOperation σ).map (pushHom r))
              (ClassicalPrestack.classicalPointAt v') ≫ θe.1)) →
      ∀ (T : SSet.Edge (valueVertexAt hv ((Prestack.underlyingPullback
          (ClassicalPrestack.deRhamMap (opTransport hlift hfac r))).app _ n)) (valueVertexAt hyb n))
        (T' : SSet.Edge (valueVertexAt hv' ((Prestack.underlyingPullback
          (ClassicalPrestack.deRhamMap (opTransport hlift hfac r))).app _ n))
          (valueVertexAt hyb n)),
      T.edge = (Prestack.qcohFamily (opFibre hlift hfac (endPart r)).deRham).app _
        (e.edge, (Prestack.QCoh (opFibre hlift hfac (endPart r)).deRham : SSet.{u + 1}).σ 0 n) →
      T'.edge = (Prestack.qcohFamily (opFibre hlift hfac (endPart r)).deRham).app _
        (e'.edge, (Prestack.QCoh (opFibre hlift hfac (endPart r)).deRham : SSet.{u + 1}).σ 0 n) →
      ∀ {p p₁ l p' p₁'} (hd : fibre (levelEdgeMap (valueEdgeAt hv d)).indexHom p₁ = {p})
        (hT : fibre (levelEdgeMap T).indexHom l = {p₁})
        (hd' : fibre (levelEdgeMap (valueEdgeAt hv' d)).indexHom p₁' = {p'})
        (hT' : fibre (levelEdgeMap T').indexHom l = {p₁'})
        (u : ((vertexTuple (valueVertexAt hv m)).obj p).homology N)
        (u' : ((vertexTuple (valueVertexAt hv' m)).obj p').homology N),
        unaryClass (levelEdgeMap T) l hT N
            (unaryClass (levelEdgeMap (valueEdgeAt hv d)) p₁ hd N u) =
          unaryClass (levelEdgeMap T') l hT' N
            (unaryClass (levelEdgeMap (valueEdgeAt hv' d)) p₁' hd' N u') →
        u = 0) :
    RestrictedMovesJointlyInjective F hF σ r b b' y w w' N := by
  intro hb hb' hy R R' hRw hR'w l j j' h h' e e' he he'
  have hs := isCorrespondenceSection_sectionAt F hF σ
  obtain ⟨T, hT, hTc⟩ := exists_partTransport_transport_chains hlift @hfac hc hW (pushHom r)
  obtain ⟨x, m, n, θ, d, g, hx, hn, hg, hθp, hθ, ⟨S⟩, hd⟩ :=
    exists_isUniversalArrowTo_valueEdge hlift @hfac hc hW hs r hu T hT
  obtain ⟨v, hvb⟩ := exists_fibrePoint hlift @hfac hc hW _ b hb
  obtain ⟨v', hvb'⟩ := exists_fibrePoint hlift @hfac hc hW _ b' hb'
  obtain ⟨yb, hyy⟩ := exists_fibrePoint hlift @hfac hc hW _ y hy
  obtain ⟨-, hw₁, hw₀, -⟩ := restriction_data (r := r) R hRw
  obtain ⟨-, hw₁', -, -⟩ := restriction_data (r := r) R' hR'w
  have hv := (algebra_fibrePoint hlift @hfac hc hW _ v).symm.trans
    ((congrArg _ (hvb.trans hw₁.symm)).trans (algebra_of_edge hw 1))
  have hv' := (algebra_fibrePoint hlift @hfac hc hW _ v').symm.trans
    ((congrArg _ (hvb'.trans hw₁'.symm)).trans (algebra_of_edge hw' 1))
  have hyb := (algebra_fibrePoint hlift @hfac hc hW _ yb).symm.trans
    ((congrArg _ (hyy.trans hw₀.symm)).trans (algebra_of_edge hw 0))
  obtain ⟨-, hyn, ε, hεB, hεc, Te, hTe, Θ, hA, hΘ, key⟩ := exists_moveFactor hlift @hfac hc hW hs
    T hT hTc hn hg hθ S hB hv hyb hvb hyy hb hy hw R hRw
  obtain ⟨-, -, ε', hεB', hεc', Te', hTe', Θ', -, -, key'⟩ := exists_moveFactor hlift @hfac hc hW hs
    T hT hTc hn hg hθ S hB hv' hyb hvb' hyy hb' hy hw' R' hR'w
  refine forall_isJointlyInjective_of_eq
    (R' := SSet.Edge.mk (R.map (sectionAt F hF σ)).edge (R.map _).src_eq
      ((R.map (sectionAt F hF σ)).tgt_eq.trans hyn))
    (R₁' := SSet.Edge.mk (R'.map (sectionAt F hF σ)).edge (R'.map _).src_eq
      ((R'.map (sectionAt F hF σ)).tgt_eq.trans hyn))
    rfl rfl rfl rfl hyn rfl rfl rfl rfl N ?_ h h' e e' he he'
  intro l j j' h h' e e' he _
  obtain ⟨p⟩ := nonempty_position hv m
  obtain ⟨i⟩ := nonempty_position hv ((Prestack.underlyingPullback
    (ClassicalPrestack.deRhamMap (opTransport hlift @hfac r))).app _ n)
  obtain ⟨p'⟩ := nonempty_position hv' m
  obtain ⟨i'⟩ := nonempty_position hv' ((Prestack.underlyingPullback
    (ClassicalPrestack.deRhamMap (opTransport hlift @hfac r))).app _ n)
  have hTi := fibre_levelEdgeMap_qcohFamily Te hTe i l
  have hTi' := fibre_levelEdgeMap_qcohFamily Te' hTe' i' l
  have hDi := fibre_valueEdgeAt hv d p i
  have hDi' := fibre_valueEdgeAt hv' d p' i'
  obtain ⟨hfib, hval⟩ := key _ rfl h hTi hDi
  obtain ⟨-, hval'⟩ := key' _ rfl h' hTi' hDi'
  obtain ⟨huniv, hne⟩ := fibre_move_eq_univ hs hb j
  with_reducible
    refine isJointlyInjective_of_two_steps h h' hDi hTi hDi' hTi' hfib
      (hΘ p ((hfib.trans huniv).symm ▸ hne hr)) hA hval hval' ?_ ?_ (N := N)
  · exact (Finset.sum_congr huniv fun _ _ => rfl).trans he
  · with_reducible
      exact H m n d x θ hx hθ hθp hd v v' yb ε ε' hv hv' hyb hεB hεB' hvb hvb' hyy hεc hεc' Te Te'
        hTe hTe' hDi hTi hDi' hTi'

include hc hW in
/-- **The move of an operator at a point is slot injective** in degrees of total `N` if, at the dg
points over it, the universal map of sheaves followed by the transport to a point of the end is
injective on classes of degree `N`. -/
theorem isSlotInjective_move_of_values
    (hu : IsUniversalValue (isCorrespondenceSection_sectionAt F hF σ) (pushHom r) (𝟙 _))
    (hr : ∃ i, positionMap π (σ.map (homOfLE (Fin.zero_le 1))) i = some r)
    (hB : IsFieldAlgebra B) (b y : (pullback a (toAnimated k)) _⦋0⦌)
    (w : (pullback a (toAnimated k)) _⦋1⦌)
    (hw : (pullback.snd a (toAnimated k)).app _ w = (DGAlgebra k).σ 0 (algebraVertex B))
    (hw₁ : (pullback a (toAnimated k)).δ 1 w = b) (hw₀ : (pullback a (toAnimated k)).δ 0 w = y)
    (hwσ : (pullback.fst a (toAnimated k) ≫ ω).app _ w =
      ComposableArrows.mk₁ ((SubOperation.toOperation σ).map (pushHom r)))
    (hb : (pullback.fst a (toAnimated k) ≫ ω).app _ b =
      ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj (startPart r)))
    {N : ℤ}
    (H : ∀ (m : (Prestack.QCoh (opFibre hlift hfac (startPart r)).deRham : SSet.{u + 1}) _⦋0⦌)
      (n : (Prestack.QCoh (opFibre hlift hfac (endPart r)).deRham : SSet.{u + 1}) _⦋0⦌)
      (d : SSet.Edge m ((Prestack.underlyingPullback
        (ClassicalPrestack.deRhamMap (opTransport hlift hfac r))).app _ n))
      (x : (Prestack.QCohTensor (opFibre hlift hfac (startPart r)).deRham : SSet.{u + 1}) _⦋0⦌)
      (θ : SSet.Edge x m.1),
      x = (sectionsPullback (moduleFamilyProj k) (Hecke.fibreSpaceIso hlift hfac hc hW _).hom
          (Hecke.fibreSpaceIso_hom_base hlift hfac hc hW _)).app _
            (SSet.yonedaEquiv (partValue (startPart r)
              (isCorrespondenceSection_sectionAt F hF σ))) →
      IsCoCartesianEdge (Prestack.qcohProj _) θ.edge →
      (Prestack.qcohProj _).app _ θ.edge =
        ComposableArrows.mk₁ ((SubOperation.toFinPtd σ).map (pushHom r)) →
      (Prestack.sheafPullback (ClassicalPrestack.deRhamMap
        (opTransport hlift hfac r))).IsUniversalArrowTo
        (N := HomotopyCategory.mk n) (HomotopyCategory.homMk d.toTruncated) →
      ∀ (v : (Prestack.dgPoints (opFibre hlift hfac (startPart r)).deRham : SSet.{u + 1}) _⦋0⦌)
        (yb : (Prestack.dgPoints (opFibre hlift hfac (endPart r)).deRham : SSet.{u + 1}) _⦋0⦌)
        (e : SSet.Edge ((Prestack.dgPointsMap
          (ClassicalPrestack.deRhamMap (opTransport hlift hfac r))).app _ v) yb)
        (hv : (Prestack.dgPoints.algebra _).app _ v = algebraVertex B)
        (hyb : (Prestack.dgPoints.algebra _).app _ yb = algebraVertex B),
      (Prestack.dgPoints.algebra _).app _ e.edge = (DGAlgebra k).σ 0 (algebraVertex B) →
      fibrePoint hlift hfac hc hW _ v = b → fibrePoint hlift hfac hc hW _ yb = y →
      (∀ θe : (opTransport hlift hfac r).obj (ClassicalPrestack.classicalPointAt v) ⟶
          ClassicalPrestack.classicalPointAt yb,
        (ClassicalPrestack.classicalPoints _).app _ e.edge = ComposableArrows.mk₁ θe →
          c.app _ ((pullback.fst a (toAnimated k)).app _ w) = ComposableArrows.mk₁
            (transportHom q hlift ((SubOperation.toOperation σ).map (pushHom r))
              (ClassicalPrestack.classicalPointAt v) ≫ θe.1)) →
      ∀ (T : SSet.Edge (valueVertexAt hv ((Prestack.underlyingPullback
          (ClassicalPrestack.deRhamMap (opTransport hlift hfac r))).app _ n))
          (valueVertexAt hyb n)),
      T.edge = (Prestack.qcohFamily (opFibre hlift hfac (endPart r)).deRham).app _
        (e.edge, (Prestack.QCoh (opFibre hlift hfac (endPart r)).deRham : SSet.{u + 1}).σ 0 n) →
      ∀ {p p₁ l} (hd : fibre (levelEdgeMap (valueEdgeAt hv d)).indexHom p₁ = {p})
        (hT : fibre (levelEdgeMap T).indexHom l = {p₁})
        (u : ((vertexTuple (valueVertexAt hv m)).obj p).homology N),
        unaryClass (levelEdgeMap T) l hT N
            (unaryClass (levelEdgeMap (valueEdgeAt hv d)) p₁ hd N u) = 0 →
        u = 0)
    (j : Fin _) (e : Fin _ → ℤ) (he : ∑ z, e z = N) :
    IsSlotInjective (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r b hb).map
      (sectionAt F hF σ))) j e := by
  have hs := isCorrespondenceSection_sectionAt F hF σ
  have hy : (pullback.fst a (toAnimated k) ≫ ω).app _ y =
      ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj (endPart r)) := by
    rw [← hw₀, SSet.δ_naturality_apply, hwσ]
    exact ComposableArrows.ext₀ rfl
  obtain ⟨R, hR, hRw⟩ := exists_edge (endHom r) w
    (hwσ.trans (congrArg ComposableArrows.mk₁ toOperation_endHom.symm))
    (pointOf (raisedPart r) b hb) (pointOf (endPart r) y hy)
    (hw₁.trans (val_pointOf (raisedPart r) b hb).symm)
    (hw₀.trans (val_pointOf (endPart r) y hy).symm)
  obtain ⟨T, hT, hTc⟩ := exists_partTransport_transport_chains hlift @hfac hc hW (pushHom r)
  obtain ⟨x, m, n, θ, d, g, hx, hn, hg, hθp, hθ, ⟨S⟩, hd⟩ :=
    exists_isUniversalArrowTo_valueEdge hlift @hfac hc hW hs r hu T hT
  obtain ⟨v, hvb⟩ := exists_fibrePoint hlift @hfac hc hW _ b hb
  obtain ⟨yb, hyy⟩ := exists_fibrePoint hlift @hfac hc hW _ y hy
  have hv := (algebra_fibrePoint hlift @hfac hc hW _ v).symm.trans
    ((congrArg _ (hvb.trans hw₁.symm)).trans (algebra_of_edge hw 1))
  have hyb := (algebra_fibrePoint hlift @hfac hc hW _ yb).symm.trans
    ((congrArg _ (hyy.trans hw₀.symm)).trans (algebra_of_edge hw 0))
  obtain ⟨-, hyn, ε, hεB, hεc, Te, hTe, Θ, hA, hΘ, key⟩ := exists_moveFactor hlift @hfac hc hW hs
    T hT hTc hn hg hθ S hB hv hyb hvb hyy hb hy hw R hRw
  let R₁ : SSet.Edge ((sectionAt F hF σ).app _ (pointOf (raisedPart r) b hb).point)
      (valueVertexAt hyb n) :=
    SSet.Edge.mk (R.map (sectionAt F hF σ)).edge (R.map _).src_eq
      ((R.map (sectionAt F hF σ)).tgt_eq.trans hyn)
  obtain ⟨p⟩ := nonempty_position hv m
  obtain ⟨i⟩ := nonempty_position hv ((Prestack.underlyingPullback
    (ClassicalPrestack.deRhamMap (opTransport hlift @hfac r))).app _ n)
  obtain ⟨l⟩ := nonempty_position hyb n
  have hTi := fibre_levelEdgeMap_qcohFamily Te hTe i l
  have hDi := fibre_valueEdgeAt hv d p i
  have hl : fibre (levelEdgeMap R₁).indexHom l = {j} :=
    fibre_singleton_ofEq (R.map _) R₁ rfl (fun l j => fibre_restriction_eq hs hb hy R hR l j) l j
  obtain ⟨hfib, hval⟩ := key R₁ rfl hl hTi hDi
  obtain ⟨huniv, hne⟩ := fibre_move_eq_univ hs hb j
  with_reducible
    refine isSlotInjective_of_two_steps hl hDi hTi hfib
      (hΘ p ((hfib.trans huniv).symm ▸ hne hr)) hA hval ?_ ?_ (N := N)
  · exact (Finset.sum_congr huniv fun _ _ => rfl).trans he
  · with_reducible
      exact H m n d x θ hx hθ hθp hd v yb ε hv hyb hεB hvb hyy hεc Te hTe hDi hTi

end LanglandsTheory

end
