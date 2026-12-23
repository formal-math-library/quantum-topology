/-
The exceptional fibres of a part of a union.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.FreePieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.SideMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.SeamGraph

/-!
# Fibres inside a part

An exceptional fibre or a framed torus of a manifold with boundary is inside the manifold when it
keeps no lift of a component of the boundary.  It sees the marks to which its elements belong.  This
does not speak of the unions of the manifold, but these pieces are pieces of every union.

## Main definitions

* `UniversalPairing.Footprint.IsFibre`: the footprints of fibre classes.
* `UniversalPairing.AvoidsBoundary`: homomorphisms that keep no component of the boundary.
* `UniversalPairing.innerPieces`: the pieces of a part that keep no component of the boundary.
* `UniversalPairing.innerFibres`: the exceptional fibres.
-/

open Function Set MulAction BordismB FieldTheoryResults.UniversalPairing
open Canon (Piece)

noncomputable section

namespace UniversalPairing

section Footprint

variable {P Γ Γ' : Type} [Group P] [Group Γ] [Group Γ']

/-- **The footprint of a fibre class** with the member `h`. -/
def Footprint.IsFibre (h : P) (t : Footprint P) : Prop :=
  t.colour = 0 ∧ h ∈ t.members

theorem Footprint.IsFibre.smul {h : P} {t : Footprint P} (ht : t.IsFibre h) (c : P) :
    (c • t).IsFibre (c * h * c⁻¹) := by
  refine ⟨ht.1, ?_⟩
  change MulAut.conj c⁻¹ (c * h * c⁻¹) ∈ t.members
  convert ht.2 using 1
  simp [mul_assoc]

/-- The footprints of fibre classes are those of the marks with this property. -/
theorem Mark.isFibre_footprint {f : P →* Γ} {w : Mark Γ} {h : P} :
    (w.footprint f).IsFibre h ↔ w.IsFibre (f h) := by
  cases w with
  | fibre c hc =>
    refine ⟨fun h' => ?_, fun ⟨_, e⟩ => ⟨rfl, (Mark.fibre.inj e).symm⟩⟩
    obtain rfl : PowerClass.mk (f h) = c := h'.2
    exact ⟨hc, rfl⟩
  | rigid K hK => exact ⟨fun h' => absurd h'.1 (by simp [footprint, toFootprint, Footprint.comap]),
      fun ⟨_, e⟩ => nomatch e⟩
  | torus T hT => exact ⟨fun h' => absurd h'.1 (by simp [footprint, toFootprint, Footprint.comap]),
      fun ⟨_, e⟩ => nomatch e⟩

end Footprint

section Hom

variable {m : ℕ} {S : ClosedOrientedManifold m} {A : SigmaManifold S} {C R : Type}
  {M : ConnectedComponents S.carrier → Type} {s t : R → ConnectedComponents S.carrier}

/-- Free pieces that are homomorphisms of a group `Q` with two marks. -/
def FreePieces.ofHom {W : BasedMarks A C M s t} {Q : Type} [Group Q]
    (P : (Q →* FundamentalGroup A.carrier W.base) → W.Pt → W.Pt → Prop)
    (hP : ∀ c {θ v w}, P θ v w → P ((MulAut.conj c).toMonoidHom.comp θ) (c • v) (c • w)) :
    FreePieces W Bool Q where
  Pt := {b : (Q →* FundamentalGroup A.carrier W.base) × (Bool → W.Pt) //
    P b.1 (b.2 false) (b.2 true)}
  action :=
    { smul c b := ⟨((MulAut.conj c).toMonoidHom.comp b.1.1, fun o => c • b.1.2 o), hP c b.2⟩
      one_smul b := Subtype.ext (Prod.ext (by
        change (MulAut.conj 1).toMonoidHom.comp b.1.1 = b.1.1
        rw [map_one]
        rfl) (funext fun o => one_smul _ _))
      mul_smul c d b := Subtype.ext (Prod.ext (by
        change (MulAut.conj (c * d)).toMonoidHom.comp b.1.1 = (MulAut.conj c).toMonoidHom.comp
          ((MulAut.conj d).toMonoidHom.comp b.1.1)
        rw [map_mul]
        rfl) (funext fun o => mul_smul _ _ _)) }
  op o b := b.1.2 o
  val k b := b.1.1 k
  op_smul _ _ _ := rfl
  val_smul _ _ _ := rfl

end Hom

section Pieces

variable {m : ℕ} {S : ClosedOrientedManifold m} {A : Bool → SigmaManifold S}
  {a : ∀ x, (A x).carrier} {g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))} {hA : MarksAgree A}
  {hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s)}
  {hfin : ∀ x, Finite (orbitRel.Quotient (FundamentalGroup (A x).carrier (a x)) (sideMarks a x))}
  {R : Type} {s t : R → ConnectedComponents S.carrier}
  {outer : ∀ x, R → FundamentalGroup (A x).carrier (a x)}

/-- **Homomorphisms that avoid the boundary**: the image keeps no lift of a component of the
boundary. -/
def AvoidsBoundary {A : SigmaManifold S} {a : A.carrier} {Q : Type} [Group Q]
    (θ : Q →* FundamentalGroup A.carrier a) : Prop :=
  ∀ e : Piece a (range (boundaryInclusion A)), ¬ θ.range ≤ stabilizer _ e

theorem AvoidsBoundary.conj {A : SigmaManifold S} {a : A.carrier} {Q : Type} [Group Q]
    {θ : Q →* FundamentalGroup A.carrier a} (h : AvoidsBoundary θ)
    (c : FundamentalGroup A.carrier a) :
    AvoidsBoundary ((MulAut.conj c).toMonoidHom.comp θ) := fun e he => h (c⁻¹ • e) (by
  rintro _ ⟨k, rfl⟩
  have h1 : (c * θ k * c⁻¹) • e = e := he ⟨k, rfl⟩
  rwa [mem_stabilizer_iff, ← smul_left_cancel_iff c, smul_inv_smul, smul_smul, smul_smul])

/-- **The pieces inside a part**: homomorphisms of a group `Q` with a property `K` whose values at
`p` and `q` belong to two marks, and whose image keeps no lift of a component of the boundary. -/
def innerPieces {Q : Type} [Group Q] (p q : Q) (K : ∀ {Γ : Type} [Group Γ], (Q →* Γ) → Prop)
    (hK : ∀ {Γ : Type} [Group Γ] (c : Γ) {θ : Q →* Γ}, K θ →
      K ((MulAut.conj c).toMonoidHom.comp θ)) (x : Bool) :
    FreePieces (basedMarks g hA hinj hfin (s := s) (t := t) outer x) Bool Q :=
  .ofHom (fun (θ : Q →* FundamentalGroup (A x).carrier (a x)) (v w : sideMarks a x) =>
      (K θ ∧ AvoidsBoundary θ) ∧ v.1.IsFibre (θ p) ∧ w.1.IsFibre (θ q))
    fun c {_ _ _} h => ⟨⟨hK c h.1.1, h.1.2.conj c⟩, h.2.1.smul c, h.2.2.smul c⟩

variable (g hA hinj hfin s t outer) in
/-- **The exceptional fibres inside a part.** -/
def innerFibres (x : Bool) : FreePieces (basedMarks g hA hinj hfin (s := s) (t := t) outer x) Bool
    (Multiplicative ℤ) :=
  innerPieces (.ofAdd 1) (.ofAdd 1) (fun θ => IsExceptionalMarking .univ θ)
    (fun c _ h => (isExceptionalMarking_equiv_comp_iff (MulAut.conj c)).2 h) x

end Pieces

end UniversalPairing
