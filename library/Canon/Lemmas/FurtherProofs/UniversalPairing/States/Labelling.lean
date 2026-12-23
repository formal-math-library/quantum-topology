/-
Labels of flat bundles from marks and pieces at one base point, and their moments.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.FiniteGroups.CommonCompletion
import Canon.Lemmas.FurtherProofs.UniversalPairing.GraphMarks.Weights
import Canon.Lemmas.FurtherProofs.UniversalPairing.States.Restriction

/-!
# Labels from marks and pieces at a base point

Let `A` be a connected manifold with boundary `S`.  Let its fundamental group at a base point act on
a set of coloured points, some of which belong to components of `S`, and on sets of pieces of
several kinds, which carry elements of the group and points.  The equivariant maps of the points to
a finite set over the holonomy of a flat bundle are the points of a labelling: their states are the
values at the points on `S`, their labels are the weights of the pieces, and their marks are the
states with the transports along some arcs between components of `S`.

The integrals over all flat bundles with a given restriction to `S` are then sums over extensions of
marked sets.  So if two such manifolds have the same moments of all orders up to `d` over every
bundle on `S`, for all finite groups and sets, and if all common completions match the arcs, then
they have the same moments of order `d` for every mark.

## Main definitions

* `UniversalPairing.BasedMarks`: points and arcs at a base point.
* `UniversalPairing.BasedMarks.labelling`: the labelling of the flat bundles.

## Main results

* `UniversalPairing.labelMoment_mul_card`: the moments as sums over extensions of marked sets.
* `UniversalPairing.markMoment_eq_of_labelMoment_eq`: from the boundary to the marks.
-/

open Function Set BordismB FiniteGauge FieldTheoryResults.UniversalPairing

open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

variable {m : ℕ} {S : ClosedOrientedManifold m}

/-- **The integral over the bundles with a given restriction as a sum over extensions.**  The
function depends on the holonomy at the base point and on the transports along arcs to the
components of `S`, up to a change of the gauge at the base point. -/
theorem boundaryMean_mul_card [Nonempty S.carrier] {G : Type} [Group G] [Finite G]
    (A : SigmaManifold S) [ConnectedSpace A.carrier] {a : A.carrier}
    (g : ∀ c : ConnectedComponents S.carrier, Path a (boundaryInclusion A (Quotient.out c)))
    (τ : PathTransport S.carrier G)
    {F : (FundamentalGroup A.carrier a →* G) × (ConnectedComponents S.carrier → G) → ℝ}
    (hF : ∀ u f, F ((MulAut.conj u).toMonoidHom.comp f.1, fun c => u * f.2 c) = F f) :
    boundaryMean A τ (fun ρ => F (ρ.holonomyHom a, fun c => ρ.toFun (g c))) * Nat.card G =
      ∑ᶠ f : Extensions (fun c => peripheral (boundaryInclusion A) (g c))
        fun c => τ.holonomyHom (Quotient.out c), F f.1 := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (m + 1)) A.carrier
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 m) S.carrier
  have : PathConnectedSpace A.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := fg_fundamentalGroup A a
  have := finite_monoidHom (FundamentalGroup A.carrier a) G
  have : Finite (ConnectedComponents S.carrier) := finite_of_compact_of_discrete
  have := finite_quotient_restriction A τ
  let := Fintype.ofFinite (Quotient (gaugeSetoid (range (boundaryInclusion A))
    {ρ : PathTransport A.carrier G | ρ.comap (boundaryInclusion A) = τ}))
  let := Fintype.ofFinite (Extensions (fun c => peripheral (boundaryInclusion A) (g c))
    fun c => τ.holonomyHom (Quotient.out c))
  let := Fintype.ofFinite G
  rw [finsum_eq_sum_of_fintype, ← (bijective_toExtension_out (boundaryInclusion A) g τ
    (fun c => Quotient.out_eq c) A.isBoundary_boundaryMap.2.1.injective).sum_comp,
    Fintype.sum_prod_type, boundaryMean_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h : ∀ u, F (toExtension (boundaryInclusion A) g τ q.out u).1 =
    F (q.out.1.holonomyHom a, fun c => q.out.1.toFun (g c)) :=
      fun u => hF u⁻¹ (q.out.1.holonomyHom a, fun c => q.out.1.toFun (g c))
  rw [card_stabilizer_eq_one q.out.1 (range_nonempty _), Nat.cast_one, div_one]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun u _ => (h u).symm)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm, Nat.card_eq_fintype_card]

/-- The function of the maps to a group and a set that a map to others gives. -/
def PieceWeight.comap {G E H E' O Q : Type} [Group G] [MulAction G E] [Group H] [MulAction H E']
    (u : PieceWeight H E' O Q) {θ : G →* H} {χ : E → E'} (hχ : ∀ g e, χ (g • e) = θ g • χ e) :
    PieceWeight G E O Q where
  toFun φ ψ := u.toFun (fun q => θ (φ q)) fun o => χ (ψ o)
  conj g φ ψ := by
    simp only [map_mul, map_inv, hχ]
    exact u.conj _ _ _

/-- The weights of the pieces are invariant under conjugation. -/
theorem PieceMarking.weight_conj {κ C X W G E : Type} [Fintype κ] {O Q P : κ → Type} [Group X]
    [MulAction X W] [∀ i, MulAction X (P i)] [Group G] [MulAction G E]
    (p : PieceMarking O Q C X W P) (u : ∀ i, PieceWeight G E (O i) (Q i)) (g : G) (ρ : X →* G)
    (f : W → E) : p.weight u ((MulAut.conj g).toMonoidHom.comp ρ) (fun w => g • f w) =
      p.weight u ρ f :=
  Finset.sum_congr rfl fun i _ => finsum_congr fun _ => (u i).conj g _ _

/-- **Marks at a base point** of an `S`-manifold `A`, with arcs to the components of `S`: a set of
coloured points with an action of the fundamental group, points `M k` that belong to the component
`k` of `S`, and elements of the group that belong to arcs from the component `s x` of `S` to the
component `t x`. -/
structure BasedMarks (A : SigmaManifold S) (C : Type) (M : ConnectedComponents S.carrier → Type)
    {R : Type} (s t : R → ConnectedComponents S.carrier) where
  /-- The base point. -/
  base : A.carrier
  /-- The arcs to the components of `S`. -/
  arc (k : ConnectedComponents S.carrier) : Path base (boundaryInclusion A (Quotient.out k))
  /-- The points. -/
  Pt : Type
  [action : MulAction (FundamentalGroup A.carrier base) Pt]
  [finite : Finite (MulAction.orbitRel.Quotient (FundamentalGroup A.carrier base) Pt)]
  /-- The colours. -/
  col : Pt → C
  col_smul (x : FundamentalGroup A.carrier base) (w : Pt) : col (x • w) = col w
  /-- The points that belong to the components of `S`. -/
  mark (k : ConnectedComponents S.carrier) : M k → Pt
  /-- The elements of the group that belong to arcs between components of `S`. -/
  outer : R → FundamentalGroup A.carrier base

namespace BasedMarks

variable {A : SigmaManifold S} {C R : Type} {M : ConnectedComponents S.carrier → Type}
  {s t : R → ConnectedComponents S.carrier} (W : BasedMarks A C M s t)

instance : MulAction (FundamentalGroup A.carrier W.base) W.Pt :=
  W.action

instance : Finite (MulAction.orbitRel.Quotient (FundamentalGroup A.carrier W.base) W.Pt) :=
  W.finite

/-- The maps of the groups of the components of `S`. -/
abbrev boundaryHom (k : ConnectedComponents S.carrier) :
    FundamentalGroup S.carrier (Quotient.out k) →* FundamentalGroup A.carrier W.base :=
  peripheral (boundaryInclusion A) (W.arc k)

/-- The points as a marked set. -/
def marking : Marking Empty Empty C (FundamentalGroup A.carrier W.base) W.Pt where
  op := Empty.elim
  val := Empty.elim
  col := W.col
  op_smul o := o.elim
  val_smul q := q.elim
  col_smul := W.col_smul

/-- The common completions of two manifolds with marks, over the components of `S`. -/
abbrev IsCompletion {B : SigmaManifold S} (W' : BasedMarks B C M s t)
    (e : FundamentalGroup B.carrier W'.base →* permLimit (FundamentalGroup A.carrier W.base))
    (p : ConnectedComponents S.carrier → permLimit (FundamentalGroup A.carrier W.base))
    (α : ∀ l, W'.Pt → OrbitQuotient W.Pt (permKernel (FundamentalGroup A.carrier W.base) l)) :
    Prop :=
  IsMarkedCompletion W.marking W.boundaryHom W.mark W'.marking W'.boundaryHom W'.mark e p α

variable {G E : Type} [Group G] [MulAction G E]

/-- The equivariant maps of the points to a coloured set over a homomorphism of the groups. -/
def MapOver (c : E → C) (h : FundamentalGroup A.carrier W.base →* G) : Type :=
  {φ : W.Pt → E // (∀ x w, φ (x • w) = h x • φ w) ∧ ∀ w, c (φ w) = W.col w}

instance [Finite E] (c : E → C) (h : FundamentalGroup A.carrier W.base →* G) :
    Finite (W.MapOver c h) := by
  refine .of_injective (β := MulAction.orbitRel.Quotient (FundamentalGroup A.carrier W.base)
    W.Pt → E) (fun φ o => φ.1 o.out) fun φ ψ h => Subtype.ext (funext fun w => ?_)
  obtain ⟨x, hx⟩ : ∃ x : FundamentalGroup A.carrier W.base,
      x • (Quotient.mk (MulAction.orbitRel _ W.Pt) w).out = w :=
    MulAction.orbitRel_apply.1 ((MulAction.orbitRel _ W.Pt).symm (Quotient.mk_out w))
  rw [← hx, φ.2.1, ψ.2.1]
  exact congrArg _ (congrFun h (Quotient.mk _ w))

/-- The equivariant maps over conjugate homomorphisms correspond. -/
def mapOverConj {c : E → C} (hc : ∀ (g : G) e, c (g • e) = c e)
    (h : FundamentalGroup A.carrier W.base →* G) (g : G) :
    W.MapOver c h ≃ W.MapOver c ((MulAut.conj g).toMonoidHom.comp h) where
  toFun φ := ⟨fun w => g • φ.1 w, fun x w => by
    change g • φ.1 (x • w) = (g * h x * g⁻¹) • g • φ.1 w
    rw [φ.2.1, smul_smul, smul_smul, inv_mul_cancel_right], fun w => (hc _ _).trans (φ.2.2 w)⟩
  invFun φ := ⟨fun w => g⁻¹ • φ.1 w, fun x w => by
    have h' : φ.1 (x • w) = (g * h x * g⁻¹) • φ.1 w := φ.2.1 x w
    change g⁻¹ • φ.1 (x • w) = h x • g⁻¹ • φ.1 w
    rw [h', smul_smul, smul_smul, mul_assoc g, inv_mul_cancel_left],
    fun w => (hc _ _).trans (φ.2.2 w)⟩
  left_inv φ := Subtype.ext (funext fun w => inv_smul_smul _ _)
  right_inv φ := Subtype.ext (funext fun w => smul_inv_smul _ _)

/-- **The labelling of the flat bundles** by the equivariant maps of the points to a finite set,
with the weights of pieces as labels. -/
def labelling {κ : Type} [Fintype κ] {O Q P : κ → Type}
    [∀ i, MulAction (FundamentalGroup A.carrier W.base) (P i)]
    (p : PieceMarking O Q C (FundamentalGroup A.carrier W.base) W.Pt P) [Finite E] (c : E → C)
    (u : ∀ i, PieceWeight G E (O i) (Q i)) :
    Labelling G (∀ k, M k → E) ((∀ k, M k → E) × (R → G)) A where
  Point ρ := W.MapOver c (ρ.holonomyHom W.base)
  finite _ := inferInstance
  state {ρ} φ k z := (ρ.toFun (W.arc k))⁻¹ • φ.1 (W.mark k z)
  label {ρ} φ := p.weight u (ρ.holonomyHom W.base) φ.1
  mark {ρ} φ := (fun k z => (ρ.toFun (W.arc k))⁻¹ • φ.1 (W.mark k z), fun x =>
    (ρ.toFun (W.arc (s x)))⁻¹ * ρ.holonomyHom W.base (W.outer x) * ρ.toFun (W.arc (t x)))

variable [Nonempty S.carrier] [ConnectedSpace A.carrier] [Finite G] [Finite E]

open Classical in
/-- **Integrals over flat bundles as sums over extensions of marked sets.** -/
theorem mean_mul_card (D : Marking Empty Empty C G E) (τ : PathTransport S.carrier G)
    (μ : ∀ k, M k → E)
    {F : (FundamentalGroup A.carrier W.base →* G) × (ConnectedComponents S.carrier → G) ×
      (W.Pt → E) → ℝ}
    (hF : ∀ g f, F ((MulAut.conj g).toMonoidHom.comp f.1, fun k => g * f.2.1 k,
      fun w => g • f.2.2 w) = F f) :
    boundaryMean A τ (fun ρ => ∑ᶠ φ : W.MapOver D.col (ρ.holonomyHom W.base),
        if (fun k z => (ρ.toFun (W.arc k))⁻¹ • φ.1 (W.mark k z)) = μ then
          F (ρ.holonomyHom W.base, fun k => ρ.toFun (W.arc k), φ.1) else 0) * Nat.card G =
      ∑ᶠ f : MarkedExtensions W.marking W.boundaryHom W.mark D
        (fun k => τ.holonomyHom (Quotient.out k)) μ, F f.1 := by
  have := fg_fundamentalGroup A W.base
  have := finite_monoidHom (FundamentalGroup A.carrier W.base) G
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 m) S.carrier
  have : Finite (ConnectedComponents S.carrier) := finite_of_compact_of_discrete
  let H : (FundamentalGroup A.carrier W.base →* G) × (ConnectedComponents S.carrier → G) → ℝ :=
    fun f => ∑ᶠ φ : W.MapOver D.col f.1,
      if (fun k z => (f.2 k)⁻¹ • φ.1 (W.mark k z)) = μ then F (f.1, f.2, φ.1) else 0
  refine (boundaryMean_mul_card A W.arc τ (F := H) fun g f => ?_).trans ?_
  · refine (finsum_comp_equiv (W.mapOverConj D.col_smul f.1 g)).symm.trans
      (finsum_congr fun φ => ?_)
    have h : (fun k z => (g * f.2 k)⁻¹ • g • φ.1 (W.mark k z)) =
        fun k z => (f.2 k)⁻¹ • φ.1 (W.mark k z) :=
      funext fun k => funext fun z => by rw [mul_inv_rev, mul_smul, inv_smul_smul]
    change (if (fun k z => (g * f.2 k)⁻¹ • g • φ.1 (W.mark k z)) = μ then _ else 0) = _
    rw [h, ← hF g (f.1, f.2, φ.1)]
    rfl
  · have := finite_markedExtensions (a := W.boundaryHom) (m := W.mark) (B := D)
      (σ := fun k => τ.holonomyHom (Quotient.out k)) (μ := μ) W.marking
    let := fun f : (FundamentalGroup A.carrier W.base →* G) ×
      (ConnectedComponents S.carrier → G) => Fintype.ofFinite (W.MapOver D.col f.1)
    let := Fintype.ofFinite (Extensions W.boundaryHom fun k => τ.holonomyHom (Quotient.out k))
    let := Fintype.ofFinite (MarkedExtensions W.marking W.boundaryHom W.mark D
      (fun k => τ.holonomyHom (Quotient.out k)) μ)
    simp only [H, finsum_eq_sum_of_fintype]
    rw [← Fintype.sum_sigma']
    let e : MarkedExtensions W.marking W.boundaryHom W.mark D
        (fun k => τ.holonomyHom (Quotient.out k)) μ →
        Σ f : Extensions W.boundaryHom fun k => τ.holonomyHom (Quotient.out k),
          W.MapOver D.col f.1.1 :=
      fun f => ⟨⟨(f.1.1, f.1.2.1), f.2.map_hom⟩, f.1.2.2, f.2.map_smul, f.2.map_col⟩
    refine (Fintype.sum_of_injective e (fun f f' h => ?_) (fun f => F f.1) _
      (fun f hf => if_neg fun h => hf ?_) fun f => (if_pos ?_).symm).symm
    · exact Subtype.ext (congrArg (fun z : Σ f : Extensions W.boundaryHom fun k =>
        τ.holonomyHom (Quotient.out k), W.MapOver D.col f.1.1 => (z.1.1.1, z.1.1.2, z.2.1)) h)
    · exact ⟨⟨(f.1.1.1, f.1.1.2, f.2.1),
        { map_smul := f.2.2.1
          map_op := fun o => o.elim
          map_val := fun q => q.elim
          map_col := f.2.2.2
          map_hom := f.1.2
          map_mark := fun k z => inv_smul_eq_iff.1 (congrFun (congrFun h k) z) }⟩, rfl⟩
    · exact funext fun k => funext fun z => inv_smul_eq_iff.2 (f.2.map_mark k z)

end BasedMarks

variable {C R : Type} {M : ConnectedComponents S.carrier → Type}
  {s t : R → ConnectedComponents S.carrier} [Nonempty S.carrier] {A : Bool → SigmaManifold S}
  (W : ∀ x, BasedMarks (A x) C M s t) {κ : Type} [Fintype κ] {O Q : κ → Type} {P : Bool → κ → Type}
  [∀ x i, MulAction (FundamentalGroup (A x).carrier (W x).base) (P x i)]
  (p : ∀ x, PieceMarking O Q C (FundamentalGroup (A x).carrier (W x).base) (W x).Pt (P x))

/-- **The moments of the labels as sums over extensions of marked sets.** -/
theorem labelMoment_mul_card (x : Bool) [ConnectedSpace (A x).carrier] {G E : Type} [Group G]
    [Finite G] [MulAction G E] [Finite E] (D : Marking Empty Empty C G E)
    (u : ∀ i, PieceWeight G E (O i) (Q i)) (τ : PathTransport S.carrier G) (μ : ∀ k, M k → E)
    (i : ℕ) : labelMoment (fun x => (W x).labelling (p x) D.col u) x τ μ i * Nat.card G =
      ∑ᶠ f : MarkedExtensions (W x).marking (W x).boundaryHom (W x).mark D
        (fun k => τ.holonomyHom (Quotient.out k)) μ, (p x).weight u f.1.1 f.1.2.2 ^ i :=
  (W x).mean_mul_card D τ μ (F := fun f => (p x).weight u f.1 f.2.2 ^ i) fun g f =>
    congrArg (· ^ i) ((p x).weight_conj u g f.1 f.2.2)

/-- **From the boundary to the marks.**  If the moments of all orders up to `d` of two connected
`S`-manifolds agree over every bundle on `S` and every state, for all finite groups and sets, and if
all common completions match the arcs between components of `S`, then the moments of order `d` agree
for every mark. -/
theorem markMoment_eq_of_labelMoment_eq [∀ x, ConnectedSpace (A x).carrier]
    (houter : ∀ e q α e' q' α', (W false).IsCompletion (W false) e q α →
      (W false).IsCompletion (W true) e' q' α' → ∀ x,
        (q (s x))⁻¹ * e ((W false).outer x) * q (t x) =
          (q' (s x))⁻¹ * e' ((W true).outer x) * q' (t x)) {d : ℕ}
    (h : ∀ i ≤ d, ∀ (G E : Type) [Group G] [Finite G] [MulAction G E] [Finite E] (c : E → C),
      (∀ (g : G) e, c (g • e) = c e) → ∀ (u : ∀ i, PieceWeight G E (O i) (Q i)) τ μ,
        labelMoment (fun x => (W x).labelling (p x) c u) false τ μ i =
          labelMoment (fun x => (W x).labelling (p x) c u) true τ μ i)
    {G E : Type} [Group G] [Finite G] [MulAction G E] [Finite E] {c : E → C}
    (hc : ∀ (g : G) e, c (g • e) = c e) (u : ∀ i, PieceWeight G E (O i) (Q i))
    (τ : PathTransport S.carrier G) (μ : ∀ k, M k → E) (z : (∀ k, M k → E) × (R → G)) :
    markMoment (fun x => (W x).labelling (p x) c u) false τ μ z d =
      markMoment (fun x => (W x).labelling (p x) c u) true τ μ z d := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 m) S.carrier
  have : Finite (ConnectedComponents S.carrier) := finite_of_compact_of_discrete
  have := fg_fundamentalGroup (A false) (W false).base
  have := fg_fundamentalGroup (A true) (W true).base
  have hsum : ∀ i ≤ d, ∀ (G E : Type) [Group G] [Finite G] [MulAction G E] [Finite E]
      (D : Marking Empty Empty C G E) (u : ∀ i, PieceWeight G E (O i) (Q i))
      (σ : ∀ k : ConnectedComponents S.carrier, FundamentalGroup S.carrier (Quotient.out k) →* G)
      (μ : ∀ k, M k → E),
        ∑ᶠ f : MarkedExtensions (W false).marking (W false).boundaryHom (W false).mark D σ μ,
            (p false).weight u f.1.1 f.1.2.2 ^ i =
          ∑ᶠ f : MarkedExtensions (W true).marking (W true).boundaryHom (W true).mark D σ μ,
            (p true).weight u f.1.1 f.1.2.2 ^ i := fun i hi G E _ _ _ _ D u σ μ => by
    obtain ⟨τ, hτ⟩ := PathTransport.exists_forall_holonomyHom_eq
      (fun c : ConnectedComponents S.carrier => Quotient.out c) (fun c => Quotient.out_eq c) σ
    obtain rfl : (fun k => τ.holonomyHom (Quotient.out k)) = σ := funext hτ
    exact (labelMoment_mul_card W p false D u τ μ i).symm.trans
      ((congrArg (· * (Nat.card G : ℝ)) (h i hi G E D.col D.col_smul u τ μ)).trans
        (labelMoment_mul_card W p true D u τ μ i))
  have hsame : SameExtensions (W false).marking (W false).boundaryHom (W false).mark
      (W true).marking (W true).boundaryHom (W true).mark := fun G E _ _ _ _ D σ μ => by
    have := finite_monoidHom (FundamentalGroup (A false).carrier (W false).base) G
    have := finite_monoidHom (FundamentalGroup (A true).carrier (W true).base) G
    have := finite_markedExtensions (a := (W false).boundaryHom) (m := (W false).mark) (B := D)
      (σ := σ) (μ := μ) (W false).marking
    have := finite_markedExtensions (a := (W true).boundaryHom) (m := (W true).mark) (B := D)
      (σ := σ) (μ := μ) (W true).marking
    have hone : ∀ (I : Type) [Finite I], ∑ᶠ _ : I, (1 : ℝ) = Nat.card I := fun I _ => by
      let := Fintype.ofFinite I
      rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_one,
        Nat.card_eq_fintype_card]
    have := hsum 0 d.zero_le G E D (fun i => ⟨fun _ _ => 0, fun _ _ _ => rfl⟩) σ μ
    simp only [pow_zero, hone] at this
    exact Nat.cast_injective this
  let H : ∀ x, Set ((FundamentalGroup (A x).carrier (W x).base →* G) ×
      (ConnectedComponents S.carrier → G) × ((W x).Pt → E)) := fun x =>
    {f | μ = z.1 ∧ ∀ y, (f.2.1 (s y))⁻¹ * f.1 ((W x).outer y) * f.2.1 (t y) = z.2 y}
  let D : Marking Empty Empty C G E :=
    ⟨Empty.elim, Empty.elim, c, fun o => o.elim, fun q => q.elim, hc⟩
  have hmark : ∀ x, markMoment (fun x => (W x).labelling (p x) c u) x τ μ z d * Nat.card G =
      ∑ᶠ f ∈ MarkedExtensions (W x).marking (W x).boundaryHom (W x).mark D
        (fun k => τ.holonomyHom (Quotient.out k)) μ ∩ H x, (p x).weight u f.1 f.2.2 ^ d :=
      fun x => by
    refine Eq.trans (congrArg (· * (Nat.card G : ℝ)) (boundaryMean_congr _ _ fun ρ _ =>
      finsum_congr fun f => ?_)) (((W x).mean_mul_card D τ μ
        (F := (H x).indicator fun f => (p x).weight u f.1 f.2.2 ^ d) fun g f => ?_).trans ?_)
    · rw [indicator_apply]
      by_cases h : ((W x).labelling (p x) c u).state f = μ
      · have key : ((W x).labelling (p x) c u).mark f = z ↔ _ :=
          Prod.ext_iff.trans (and_congr (Eq.congr_left h) funext_iff)
        refine Eq.trans ?_ (if_pos h).symm
        by_cases h' : ((W x).labelling (p x) c u).mark f = z
        · exact (if_pos ⟨h, h'⟩).trans (if_pos (key.1 h')).symm
        · exact (if_neg fun h'' => h' h''.2).trans (if_neg fun h'' => h' (key.2 h'')).symm
      · exact (if_neg fun h' => h h'.1).trans (if_neg h).symm
    · have h : ((MulAut.conj g).toMonoidHom.comp f.1, (fun k => g * f.2.1 k),
          fun w => g • f.2.2 w) ∈ H x ↔ f ∈ H x := and_congr_right' <| forall_congr' fun y => by
        change (g * f.2.1 (s y))⁻¹ * (g * f.1 ((W x).outer y) * g⁻¹) * (g * f.2.1 (t y)) = _ ↔ _
        refine Eq.congr_left ?_
        group
      simp only [indicator_apply, h, (p x).weight_conj]
    · rw [finsum_set_coe_eq_finsum_mem, finsum_mem_def, finsum_mem_def, indicator_indicator]
  refine mul_right_cancel₀ (Nat.cast_ne_zero.2 (Nat.card_pos (α := G)).ne')
    ((hmark false).trans (Eq.trans ?_ (hmark true).symm))
  refine finsum_markedExtensions_inter_eq (F := (fun f => (p false).weight u f.1 f.2.2 ^ d,
    fun f => (p true).weight u f.1 f.2.2 ^ d)) (fun G E _ _ _ => {F |
      ∃ u : ∀ i, PieceWeight G E (O i) (Q i), F = (fun f => (p false).weight u f.1 f.2.2 ^ d,
        fun f => (p true).weight u f.1 f.2.2 ^ d)}) ?_ hsame ?_ ⟨u, rfl⟩ _ _ ?_
  · rintro G E H E' _ _ _ _ D D' x hx _ ⟨u, rfl⟩
    exact ⟨fun i => (u i).comap hx.map_smul, rfl⟩
  · rintro G E _ _ _ _ D _ ⟨u, rfl⟩ σ μ
    exact hsum d le_rfl G E D u σ μ
  · intro e q α e' q' α' he he' k x
    refine and_congr_right' (forall_congr' fun y => ?_)
    have h : ∀ {Y : Type} [Group Y]
        (j : Y →* permLimit (FundamentalGroup (A false).carrier (W false).base))
        (r : ConnectedComponents S.carrier →
          permLimit (FundamentalGroup (A false).carrier (W false).base)) (v : Y),
        (x.1 (permProj _ k (r (s y))) * x.2.1 (s y))⁻¹ * x.1 (permProj _ k (j v)) *
            (x.1 (permProj _ k (r (t y))) * x.2.1 (t y)) =
          (x.2.1 (s y))⁻¹ * x.1 (permProj _ k ((r (s y))⁻¹ * j v * r (t y))) * x.2.1 (t y) :=
      fun j r v => by
        simp only [map_mul, map_inv]
        group
    refine Eq.congr_left ((h e q _).trans ?_)
    rw [houter e q α e' q' α' he he' y]
    exact (h e' q' _).symm

end UniversalPairing
