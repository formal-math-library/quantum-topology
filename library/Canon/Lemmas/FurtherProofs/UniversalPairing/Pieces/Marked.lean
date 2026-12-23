/-
Sums over the marked rigid pieces of a space with a flat bundle.
-/
import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Unsplit

/-!
# Marked rigid pieces of a space

The markings of rigid pieces of the fundamental groups of a space by a group `Q`, at all base
points and up to paths, are the marked rigid pieces of the space.  For a closed three-manifold and
the group `Q` of a hyperbolic manifold of finite volume they are the hyperbolic pieces of this
kind, each with its isomorphisms with `Q`.

A flat bundle on the space restricts to each marked piece, to a homomorphism of `Q` up to
conjugation.  The sum of the values of a class function over all marked pieces is an invariant of
the bundle.

## Main definitions

* `UniversalPairing.MarkedPiece Q M`: the marked rigid pieces.
* `UniversalPairing.IsClassFunction`: functions of homomorphisms up to conjugation.
* `UniversalPairing.markSum`: the sum over the marked pieces.
* `UniversalPairing.MatchesPieces`: a family of spaces with the marked pieces of one space.

## Main results

* `UniversalPairing.markSum_gauge`: isomorphic bundles have the same sum.
* `UniversalPairing.MatchesPieces.markSum_eq_sum`: the sum of a space cut into others.
* `UniversalPairing.markSum_comap_homeomorph`: homeomorphisms keep the sums.
-/

open Function CategoryTheory

noncomputable section

namespace UniversalPairing

universe u

section Marked

variable (Q : Type*) [Group Q] (M : Type u) [TopologicalSpace M]

/-- A marking of a rigid piece of the fundamental group at some point of the space. -/
def PointedMarking : Type _ := Σ x : M, {θ : Q →* FundamentalGroup M x // IsRigidMarking θ}

variable {Q M}

/-- A path class carries one marking to another. -/
def Carries {x y : M} (p : FundamentalGroupoid.mk x ⟶ .mk y) (θ : Q →* FundamentalGroup M x)
    (θ' : Q →* FundamentalGroup M y) : Prop :=
  ∀ q, (θ q).toArrow ≫ p = p ≫ (θ' q).toArrow

variable (Q M)

/-- Markings are related when a path carries one to the other. -/
def markingSetoid : Setoid (PointedMarking Q M) where
  r a b := ∃ p, Carries p a.2.1 b.2.1
  iseqv :=
    { refl := fun a => ⟨𝟙 _, fun q => by rw [Category.comp_id, Category.id_comp]⟩
      symm := fun {a b} ⟨p, hp⟩ => ⟨inv p, fun q => by
        rw [IsIso.comp_inv_eq, Category.assoc, hp, IsIso.inv_hom_id_assoc]⟩
      trans := fun {a b c} ⟨p, hp⟩ ⟨r, hr⟩ => ⟨p ≫ r, fun q => by
        rw [← Category.assoc, hp, Category.assoc, hr, Category.assoc]⟩ }

/-- **The marked rigid pieces of a space**, with markings by the group `Q`. -/
def MarkedPiece : Type _ := Quotient (markingSetoid Q M)

end Marked

variable {Q G A : Type*} [Group Q] [Group G] {M N : Type u} [TopologicalSpace M]
  [TopologicalSpace N]

/-- A path class carries one marking to another when its image does, if the map is injective on
fundamental groups. -/
theorem Carries.of_map {f : C(N, M)} {x y : N} (hf : Injective (FundamentalGroup.map f x))
    {p : FundamentalGroupoid.mk x ⟶ .mk y} {θ : Q →* FundamentalGroup N x}
    {θ' : Q →* FundamentalGroup N y}
    (h : Carries ((FundamentalGroupoid.map f).map p) ((FundamentalGroup.map f x).comp θ)
      ((FundamentalGroup.map f y).comp θ')) : Carries p θ θ' := fun q => by
  have e : (θ q).toArrow = p ≫ (θ' q).toArrow ≫ inv p := by
    refine hf (a₂ := FundamentalGroup.fromArrow (p ≫ (θ' q).toArrow ≫ inv p)) ?_
    change (FundamentalGroupoid.map f).map (θ q).toArrow =
      (FundamentalGroupoid.map f).map (p ≫ (θ' q).toArrow ≫ inv p)
    rw [Functor.map_comp, Functor.map_comp, Functor.map_inv, ← Category.assoc, IsIso.eq_comp_inv]
    exact h q
  rw [e, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- A function of homomorphisms that does not change under conjugation. -/
def IsClassFunction (w : (Q →* G) → A) : Prop :=
  ∀ (g : G) (σ τ : Q →* G), (∀ q, τ q = g * σ q * g⁻¹) → w τ = w σ

/-- The value of a function at a marked piece of a space with a flat bundle. -/
def markValue (w : (Q →* G) → A) (ρ : PathTransport M G) (a : PointedMarking Q M) : A :=
  w ((ρ.holonomyHom a.1).comp a.2.1)

/-- The holonomies at two points are conjugate by the transport of a path. -/
theorem holonomyHom_eq_conj (ρ : PathTransport M G) {x y : M} (p : Path x y)
    {c : FundamentalGroup M x} {d : FundamentalGroup M y}
    (h : c.toArrow ≫ FundamentalGroupoid.fromPath (.mk p) =
      FundamentalGroupoid.fromPath (.mk p) ≫ d.toArrow) :
    ρ.holonomyHom y d = (ρ.toFun p)⁻¹ * ρ.holonomyHom x c * ((ρ.toFun p)⁻¹)⁻¹ := by
  induction c using Quotient.inductionOn with
  | _ c =>
    induction d using Quotient.inductionOn with
    | _ d =>
      have h' : (c.trans p).Homotopic (p.trans d) := Path.Homotopic.Quotient.exact h
      have e := ρ.map_homotopic h'
      rw [ρ.map_trans, ρ.map_trans] at e
      change (ρ.toFun d)⁻¹ = (ρ.toFun p)⁻¹ * (ρ.toFun c)⁻¹ * ((ρ.toFun p)⁻¹)⁻¹
      have hd : ρ.toFun d = (ρ.toFun p)⁻¹ * ρ.toFun c * ρ.toFun p := by
        rw [mul_assoc, e, inv_mul_cancel_left]
      rw [hd]
      group

/-- Markings related by a path have the same value. -/
theorem markValue_eq {w : (Q →* G) → A} (hw : IsClassFunction w) (ρ : PathTransport M G)
    {a b : PointedMarking Q M} (h : (markingSetoid Q M).r a b) :
    markValue w ρ a = markValue w ρ b := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain rfl : FundamentalGroupoid.fromPath (.mk γ) = p := hγ
  exact (hw _ _ _ fun q => holonomyHom_eq_conj ρ γ (hp q)).symm

variable [AddCommMonoid A]

/-- **The sum over the marked pieces** of the values of a function at the restrictions of a flat
bundle. -/
def markSum (w : (Q →* G) → A) (ρ : PathTransport M G) : A :=
  ∑ᶠ e : MarkedPiece Q M, markValue w ρ (Quotient.out e)

/-- Isomorphic bundles have the same sum. -/
theorem markSum_gauge {w : (Q →* G) → A} (hw : IsClassFunction w) (ρ : PathTransport M G)
    (k : M → G) : markSum w (ρ.gauge k) = markSum w ρ :=
  finsum_congr fun e => hw (k (Quotient.out e).1)⁻¹ _ _ fun q => by
    rw [inv_inv]
    exact ρ.holonomyHom_gauge k _ _

/-- Maps from several spaces match the marked pieces of these with those of one space. -/
structure MatchesPieces (Q : Type*) [Group Q] {ι : Type*} {N : ι → Type u}
    [∀ i, TopologicalSpace (N i)] (f : ∀ i, C(N i, M)) : Prop where
  /-- Markings go to markings. -/
  marking : ∀ i x (θ : Q →* FundamentalGroup (N i) x), IsRigidMarking θ →
    IsRigidMarking ((FundamentalGroup.map (f i) x).comp θ)
  /-- Markings with related images belong to the same space. -/
  index_eq : ∀ i j x y (θ : Q →* FundamentalGroup (N i) x) (θ' : Q →* FundamentalGroup (N j) y),
    IsRigidMarking θ → IsRigidMarking θ' → ∀ p, Carries p ((FundamentalGroup.map (f i) x).comp θ)
      ((FundamentalGroup.map (f j) y).comp θ') → i = j
  /-- Markings with related images are related. -/
  related : ∀ i x y (θ θ' : Q →* FundamentalGroup (N i) _),
    IsRigidMarking θ → IsRigidMarking θ' → ∀ p, Carries p ((FundamentalGroup.map (f i) x).comp θ)
      ((FundamentalGroup.map (f i) y).comp θ') → ∃ r, Carries r θ θ'
  /-- Every marking is related to the image of one. -/
  exists_related : ∀ y (θ : Q →* FundamentalGroup M y), IsRigidMarking θ →
    ∃ i x, ∃ θ' : Q →* FundamentalGroup (N i) x, IsRigidMarking θ' ∧
      ∃ p, Carries p ((FundamentalGroup.map (f i) x).comp θ') θ

namespace MatchesPieces

variable {ι : Type*} {N : ι → Type u} [∀ i, TopologicalSpace (N i)] {f : ∀ i, C(N i, M)}

/-- The image of a marking. -/
def image (hf : MatchesPieces Q f) (i : ι) (a : PointedMarking Q (N i)) : PointedMarking Q M :=
  ⟨f i a.1, (FundamentalGroup.map (f i) a.1).comp a.2.1, hf.marking _ _ _ a.2.2⟩

/-- Related markings have related images. -/
theorem image_rel (hf : MatchesPieces Q f) (i : ι) {a b : PointedMarking Q (N i)}
    (h : (markingSetoid Q (N i)).r a b) :
    (markingSetoid Q M).r (hf.image i a) (hf.image i b) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨(FundamentalGroupoid.map (f i)).map p, fun q => ?_⟩
  have := congrArg (FundamentalGroupoid.map (f i)).map (hp q)
  rwa [Functor.map_comp, Functor.map_comp] at this

/-- The image of a marked piece. -/
def toPiece (hf : MatchesPieces Q f) (e : Σ i, MarkedPiece Q (N i)) : MarkedPiece Q M :=
  Quotient.map (hf.image e.1) (fun _ _ => hf.image_rel e.1) e.2

/-- The marked pieces of the space are the images of those of the family. -/
theorem bijective_toPiece (hf : MatchesPieces Q f) : Bijective hf.toPiece := by
  refine ⟨?_, fun b => ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        obtain ⟨p, hp⟩ := Quotient.exact h
        obtain rfl := hf.index_eq i j _ _ _ _ a.2.2 b.2.2 p hp
        exact congrArg (Sigma.mk i) (Quotient.sound (hf.related i _ _ _ _ a.2.2 b.2.2 p hp))
  · induction b using Quotient.inductionOn with
    | _ b =>
      obtain ⟨i, x, θ', hθ', h⟩ := hf.exists_related b.1 b.2.1 b.2.2
      exact ⟨⟨i, Quotient.mk _ ⟨x, θ', hθ'⟩⟩, Quotient.sound h⟩

/-- A space has finitely many marked pieces when the members of a finite family have. -/
theorem finite_markedPiece (hf : MatchesPieces Q f) [Finite ι]
    [∀ i, Finite (MarkedPiece Q (N i))] : Finite (MarkedPiece Q M) :=
  .of_surjective _ hf.bijective_toPiece.2

/-- **The sum over the marked pieces is the sum of those of the family.** -/
theorem markSum_eq_sum (hf : MatchesPieces Q f) [Fintype ι] [∀ i, Finite (MarkedPiece Q (N i))]
    {w : (Q →* G) → A} (hw : IsClassFunction w) (ρ : PathTransport M G) :
    markSum w ρ = ∑ i, markSum w (ρ.comap (f i)) := by
  have := hf.finite_markedPiece
  have := fun i => Fintype.ofFinite (MarkedPiece Q (N i))
  have := Fintype.ofFinite (MarkedPiece Q M)
  simp only [markSum, finsum_eq_sum_of_fintype]
  rw [← Fintype.sum_sigma', ← (Equiv.ofBijective _ hf.bijective_toPiece).sum_comp]
  refine Fintype.sum_congr _ _ fun e => ?_
  have h1 : markValue w (ρ.comap (f e.1)) (Quotient.out e.2) =
      markValue w ρ (hf.image e.1 (Quotient.out e.2)) := by
    refine congrArg w (MonoidHom.ext fun q => ?_)
    change (ρ.comap (f e.1)).holonomyHom _ (e.2.out.2.1 q) =
      ρ.holonomyHom _ (FundamentalGroup.map (f e.1) _ (e.2.out.2.1 q))
    generalize e.2.out.2.1 q = c
    induction c using Quotient.inductionOn with
    | _ c => rfl
  rw [h1]
  refine markValue_eq hw ρ (Quotient.exact ((Quotient.out_eq _).trans ?_))
  exact (congrArg (fun d => hf.toPiece ⟨e.1, d⟩) (Quotient.out_eq e.2)).symm

end MatchesPieces

/-- A homeomorphism matches the marked pieces. -/
theorem matchesPieces_homeomorph (e : N ≃ₜ M) :
    MatchesPieces Q fun _ : Unit => (e : C(N, M)) where
  marking _ x _ h := (isRigidMarking_equiv_comp_iff (MulEquiv.ofBijective _
    (FundamentalGroup.map_homeomorph_bijective e x))).2 h
  index_eq _ _ _ _ _ _ _ _ _ _ := rfl
  related _ x y θ θ' _ _ p hp := by
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    let γ' : Path x y := (γ.map e.symm.continuous).cast (e.symm_apply_apply x).symm
      (e.symm_apply_apply y).symm
    have hγ : γ'.map e.continuous = γ := Path.ext (funext fun t => e.apply_symm_apply (γ t))
    refine ⟨FundamentalGroupoid.fromPath (.mk γ'), Carries.of_map
      (FundamentalGroup.map_homeomorph_bijective e x).1 ?_⟩
    rw [← hγ] at hp
    exact hp
  exists_related y θ hθ := by
    obtain ⟨x, rfl⟩ := e.surjective y
    let E := MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective e x)
    refine ⟨(), x, E.symm.toMonoidHom.comp θ, (isRigidMarking_equiv_comp_iff E.symm).2 hθ, 𝟙 _,
      fun q => ?_⟩
    rw [Category.comp_id, Category.id_comp]
    exact E.apply_symm_apply (θ q)

/-- **Homeomorphisms keep the sums over the marked pieces.** -/
theorem markSum_comap_homeomorph [Finite (MarkedPiece Q N)] (e : N ≃ₜ M) {w : (Q →* G) → A}
    (hw : IsClassFunction w) (ρ : PathTransport M G) :
    markSum w (ρ.comap (e : C(N, M))) = markSum w ρ := by
  rw [(matchesPieces_homeomorph e).markSum_eq_sum hw ρ, Fintype.sum_unique]

end UniversalPairing
