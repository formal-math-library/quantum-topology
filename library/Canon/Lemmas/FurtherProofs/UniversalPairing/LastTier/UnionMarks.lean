/-
The marks of a union of two manifolds with the same boundary.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Cut
import Canon.Lemmas.FurtherProofs.UniversalPairing.NaturalPoints
import Canon.Lemmas.FurtherProofs.UniversalPairing.States.Labelling

/-!
# The marks of a union

Natural sets of coloured points of groups are given, and two manifolds with boundary `S` have sets
of points with an action of their fundamental groups.  The points of the two manifolds are the marks
of their unions when they correspond to points of the fundamental group of each union, and the
equivariant maps on a union are the pairs of equivariant maps on its two parts which agree on `S`.

## Main definitions

* `UniversalPairing.IsPart`: the inclusions of the parts of unions.
* `UniversalPairing.UnionMarks`: points that are the marks of all unions.
* `UniversalPairing.UnionMarks.restriction`: the labels of unions restrict to the parts.
-/

open Function Set FiniteGauge BordismB FieldTheoryResults.UniversalPairing FundamentalGroup

noncomputable section

namespace UniversalPairing

variable {m : ℕ} {S : ClosedOrientedManifold m} {A : Bool → SigmaManifold S}

variable (A) in
/-- A map is the inclusion of the manifold `A x` as a part of a union. -/
def IsPart (x : Bool) {X : ClosedOrientedManifold (m + 1)} (i : C((A x).carrier, X.carrier)) :
    Prop :=
  ∃ y j, (∃ a b, (A x).IsUnionAlong (A y) a b X i j) ∨ ∃ a b, (A y).IsUnionAlong (A x) a b X j i

theorem isPart_left {x y a b X i j} (h : (A x).IsUnionAlong (A y) a b X i j) :
    IsPart A x (unionLeft h) :=
  ⟨y, j, .inl ⟨a, b, h⟩⟩

theorem isPart_right {x y a b X i j} (h : (A x).IsUnionAlong (A y) a b X i j) :
    IsPart A y (unionRight h) :=
  ⟨x, i, .inr ⟨a, b, h⟩⟩

theorem unionLeft_boundary {x y a b X i j} (h : (A x).IsUnionAlong (A y) a b X i j)
    (p : S.carrier) : unionLeft h (boundaryInclusion (A x) p) =
      unionRight h (boundaryInclusion (A y) p) :=
  (h.2.2.2.2.2.2.2.1 _ _).2 ⟨p, rfl, rfl⟩

variable {C : Type} {M : ConnectedComponents S.carrier → Type} {R : Type}
  {s t : R → ConnectedComponents S.carrier}

/-- The path in a union from the one base point through a component of `S` to the other one. -/
def unionPath (W : ∀ x, BasedMarks (A x) C M s t) {x y a b X i j}
    (h : (A x).IsUnionAlong (A y) a b X i j) (k : ConnectedComponents S.carrier) :
    Path (unionLeft h (W x).base) (unionRight h (W y).base) :=
  (((W x).arc k).map (unionLeft h).continuous).trans
    ((((W y).arc k).map (unionRight h).continuous).symm.cast (unionLeft_boundary h _) rfl)

/-- **Points that are the marks of all unions.** -/
structure UnionMarks (V : GroupPoints C) (W : ∀ x, BasedMarks (A x) C M s t) where
  /-- The mark of a union that belongs to a point of a part. -/
  mark {x : Bool} {X : ClosedOrientedManifold (m + 1)} {i : C((A x).carrier, X.carrier)}
    (hi : IsPart A x i) : (W x).Pt → V.Pt (FundamentalGroup X.carrier (i (W x).base))
  mark_smul {x : Bool} {X : ClosedOrientedManifold (m + 1)} {i : C((A x).carrier, X.carrier)}
    (hi : IsPart A x i) (g : FundamentalGroup (A x).carrier (W x).base) (w : (W x).Pt) :
    mark hi (g • w) = V.map (MulAut.conj (FundamentalGroup.map i _ g)) (mark hi w)
  col_mark {x : Bool} {X : ClosedOrientedManifold (m + 1)} {i : C((A x).carrier, X.carrier)}
    (hi : IsPart A x i) (w : (W x).Pt) : V.col (mark hi w) = (W x).col w
  /-- Homeomorphisms keep the marks of the points. -/
  map_mark {x : Bool} {X Y : ClosedOrientedManifold (m + 1)} {i : C((A x).carrier, X.carrier)}
    (hi : IsPart A x i) (e : X.carrier ≃ₜ Y.carrier)
    (he : IsPart A x ((e : C(X.carrier, Y.carrier)).comp i)) (w : (W x).Pt) :
    V.map (homeomorphEquiv e _) (mark hi w) = mark he w
  /-- A point on `S` has the same mark from both sides. -/
  map_path {x y a b X i j} (h : (A x).IsUnionAlong (A y) a b X i j)
    (k : ConnectedComponents S.carrier) (z : M k) :
    V.map (fundamentalGroupMulEquivOfPath (unionPath W h k))
      (mark (isPart_left h) ((W x).mark k z)) = mark (isPart_right h) ((W y).mark k z)
  /-- Equivariant maps on the two parts that agree on `S` come from exactly one map on the union. -/
  existsUnique {G E : Type} [Group G] [MulAction G E] {c : E → C}
    (hc : ∀ (g : G) e, c (g • e) = c e) {x y a b X i j} (h : (A x).IsUnionAlong (A y) a b X i j)
    (ρ : PathTransport X.carrier G)
    (f : (W x).MapOver c ((ρ.comap (unionLeft h)).holonomyHom (W x).base))
    (g : (W y).MapOver c ((ρ.comap (unionRight h)).holonomyHom (W y).base))
    (hfg : ∀ k z, ((ρ.comap (unionLeft h)).toFun ((W x).arc k))⁻¹ • f.1 ((W x).mark k z) =
      ((ρ.comap (unionRight h)).toFun ((W y).arc k))⁻¹ • g.1 ((W y).mark k z)) :
    ∃! f₀ : V.SpaceMap c ρ, (∀ w, f₀.toFun _ (mark (isPart_left h) w) = f.1 w) ∧
      ∀ w, f₀.toFun _ (mark (isPart_right h) w) = g.1 w

/-- An equivariant map on a space is equivariant for the group at one point. -/
theorem GroupPoints.SpaceMap.map_conj {W : GroupPoints C} {G E X : Type} [Group G]
    [MulAction G E] [TopologicalSpace X] {c : E → C} {ρ : PathTransport X G} (f : W.SpaceMap c ρ)
    {x : X} (g : FundamentalGroup X x) (w : W.Pt (FundamentalGroup X x)) :
    f.toFun x (W.map (MulAut.conj g) w) = ρ.holonomyHom x g • f.toFun x w := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  exact (congrArg (fun e => f.toFun x (W.map e w)) (mulEquivOfPath_self γ).symm).trans
    (f.map_path γ w)

namespace UnionMarks

variable {V : GroupPoints C} {W : ∀ x, BasedMarks (A x) C M s t} (U : UnionMarks V W) {G E : Type}
  [Group G] [MulAction G E] {c : E → C}

/-- The restriction to a part of an equivariant map on a union. -/
def restrict {x : Bool} {X : ClosedOrientedManifold (m + 1)} {i : C((A x).carrier, X.carrier)}
    (hi : IsPart A x i) {ρ : PathTransport X.carrier G} (f : V.SpaceMap c ρ) :
    (W x).MapOver c ((ρ.comap i).holonomyHom (W x).base) :=
  ⟨fun w => f.toFun _ (U.mark hi w), fun g w => by
    refine (congrArg (f.toFun _) (U.mark_smul hi g w)).trans ((f.map_conj _ _).trans ?_)
    induction g using Quotient.inductionOn with
    | _ γ => rfl, fun w => (f.col_apply _ _).trans (U.col_mark hi w)⟩

/-- The restrictions to the two parts agree on `S`. -/
theorem restrict_mark {x y a b X i j} (h : (A x).IsUnionAlong (A y) a b X i j)
    {ρ : PathTransport X.carrier G} (f : V.SpaceMap c ρ) (k : ConnectedComponents S.carrier)
    (z : M k) :
    ((ρ.comap (unionLeft h)).toFun ((W x).arc k))⁻¹ •
        (U.restrict (isPart_left h) f).1 ((W x).mark k z) =
      ((ρ.comap (unionRight h)).toFun ((W y).arc k))⁻¹ •
        (U.restrict (isPart_right h) f).1 ((W y).mark k z) := by
  have key : (U.restrict (isPart_right h) f).1 ((W y).mark k z) =
      (ρ.toFun (unionPath W h k))⁻¹ • (U.restrict (isPart_left h) f).1 ((W x).mark k z) :=
    (congrArg (f.toFun _) (U.map_path h k z)).symm.trans (f.map_path _ _)
  have hpath : ρ.toFun (unionPath W h k) = (ρ.comap (unionLeft h)).toFun ((W x).arc k) *
      ((ρ.comap (unionRight h)).toFun ((W y).arc k))⁻¹ := by
    rw [unionPath, ρ.map_trans, ← PathTransport.toFun_symm]
    exact congrArg _ (ρ.toFun_congr _ _ fun _ => rfl)
  rw [key, smul_smul, hpath, mul_inv_rev, inv_inv, inv_mul_cancel_left]

variable {ι : Type} [Fintype ι] {O Q : ι → Type} (L : ∀ i, GroupPieces V (O i) (Q i))
  (u : ∀ i, PieceWeight G E (O i) (Q i)) (hc : ∀ (g : G) e, c (g • e) = c e) [Finite E]
  {P : Bool → ι → Type} [∀ x i, MulAction (FundamentalGroup (A x).carrier (W x).base) (P x i)]
  (p : ∀ x, PieceMarking O Q C (FundamentalGroup (A x).carrier (W x).base) (W x).Pt (P x))

/-- **The labels of unions restrict to the parts.** -/
def restriction : (closedLabelling L u c hc (m + 1)).Restriction
    fun x => (W x).labelling (p x) c u where
  parts h := fun f => (U.restrict (isPart_left h) f, U.restrict (isPart_right h) f)
  bijOn h ρ := by
    refine ⟨fun f _ => funext fun k => funext fun z => U.restrict_mark h f k z,
      fun f _ f' _ hf => ?_, fun f hf => ?_⟩
    · refine (U.existsUnique hc h ρ (U.restrict (isPart_left h) f) (U.restrict (isPart_right h) f)
        (U.restrict_mark h f)).unique ⟨fun _ => rfl, fun _ => rfl⟩ ⟨fun w => ?_, fun w => ?_⟩
      · exact (congrArg (fun q => q.1.1 w) hf).symm
      · exact (congrArg (fun q => q.2.1 w) hf).symm
    · obtain ⟨f₀, ⟨h1, h2⟩, -⟩ := U.existsUnique hc h ρ f.1 f.2 fun k z =>
        congrFun (congrFun hf k) z
      exact ⟨f₀, trivial, Prod.ext (Subtype.ext (funext h1)) (Subtype.ext (funext h2))⟩

/-- The label of a point of a union does not depend on the order of the parts. -/
theorem label_eq_of_flip {x y a b X i j a' b' X' i' j'} (h : (A x).IsUnionAlong (A y) a b X i j)
    (h' : (A y).IsUnionAlong (A x) a' b' X' i' j') {ρ : PathTransport X.carrier G}
    {ρ' : PathTransport X'.carrier G} (f : (closedLabelling L u c hc (m + 1)).Point X ρ)
    (f' : (closedLabelling L u c hc (m + 1)).Point X' ρ')
    (hl : (U.restriction L u hc p).left h f = (U.restriction L u hc p).right h' f')
    (hr : (U.restriction L u hc p).right h f = (U.restriction L u hc p).left h' f') :
    (closedLabelling L u c hc (m + 1)).label f = (closedLabelling L u c hc (m + 1)).label f' := by
  obtain ⟨-, -, hi, hj, hii, hjj, hcov, hmeet, -⟩ := id h
  obtain ⟨-, -, hi', hj', hii', hjj', hcov', hmeet', -⟩ := id h'
  obtain ⟨e, he, he'⟩ := exists_homeomorph_of_covers hi.continuous hj.continuous hj'.continuous
    hi'.continuous hii hjj hjj' hii' hcov ((union_comm _ _).trans hcov') fun v w => by
      rw [hmeet, eq_comm (a := j' v), hmeet']
      exact exists_congr fun _ => and_comm
  obtain rfl : e ∘ i = j' := funext he
  obtain rfl : e ∘ j = i' := funext he'
  obtain rfl : ρ = ρ'.comap (e : C(X.carrier, X'.carrier)) :=
    eq_of_comap_union h (Sigma.mk.inj hl).1 (Sigma.mk.inj hr).1
  have h1 := eq_of_heq (Sigma.mk.inj hl).2
  have h2 := eq_of_heq (Sigma.mk.inj hr).2
  let f₁ : V.SpaceMap c ρ' := f'
  obtain rfl : f = f₁.comap e := by
    refine ((U.restriction L u hc p).bijOn h _).injOn trivial trivial (Prod.ext ?_ ?_)
    · refine h1.trans (Subtype.ext (funext fun w => ?_))
      exact (congrArg (f₁.toFun _) (U.map_mark (isPart_left h) e (isPart_right h') w)).symm
    · refine h2.trans (Subtype.ext (funext fun w => ?_))
      exact (congrArg (f₁.toFun _) (U.map_mark (isPart_right h) e (isPart_left h') w)).symm
  exact Finset.sum_congr rfl fun i _ => (L i).pieceSum_comap (u i) e f₁

end UnionMarks

end UniversalPairing
