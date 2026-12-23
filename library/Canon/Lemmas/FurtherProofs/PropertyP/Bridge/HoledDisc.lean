/-
Products of a surface and a disc with holes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PointPlace
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SurfaceNeck

/-!
# Surfaces times discs with holes

The product of a closed surface and the unit disc less some points of the diameter has a covering
which is branched at every one of them.  A surface is visible there if some four-manifold contains
the covering and has many solutions with insertions at parallel copies of the surface.

## Main definitions

* `FurtherProofs.PropertyP.SurfaceNeck.disc K c`: the covering of the product of the surface and
  the disc less the points `c`.
* `FurtherProofs.PropertyP.SurfaceNeck.discPlaces`: parallel copies of the surface.
* `FurtherProofs.PropertyP.SurfaceNeck.IsDiscIn K c X k`: the twisted space `X` contains the
  covering.
* `FurtherProofs.PropertyP.SurfaceNeck.IsDiscVisible n α K c`: the surface is visible there.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.SurfaceNeck

variable (K : SurfaceNeck) {m : ℕ} (c : Fin m → ℝ)

/-- The product of the surface and the unit disc less the points `c`. -/
def discRegion : Opens (ℂ × K) where
  carrier := {p | ‖p.1‖ < 1 ∧ ∀ i, p.1 ≠ c i}
  is_open' := by
    have h1 := isOpen_iInter_of_finite fun i : Fin m =>
      isOpen_ne_fun (continuous_fst (X := ℂ) (Y := K)) (continuous_const (y := (c i : ℂ)))
    rw [← ofPred_forall] at h1
    exact (isOpen_lt continuous_fst.norm continuous_const).inter h1

/-- The functions whose square roots define the covering. -/
def discLabel : Fin 2 → ℂ × K → ℂ :=
  ![fun p => K.left p.2 * ∏ i, (p.1 - c i), fun p => K.right p.2]

theorem isLabelling_disc :
    IsLabelling (𝓘(ℝ, ℂ).prod (𝓡 2)) (K.discLabel c) (K.discRegion c) where
  contMDiffOn := by
    refine Fin.forall_fin_two.2 ⟨?_, (K.contMDiff_right.comp contMDiff_snd).contMDiffOn⟩
    have h1 : ContDiff ℝ ∞ fun z : ℂ => ∏ i, (z - c i) :=
      contDiff_prod fun i _ => contDiff_id.sub contDiff_const
    exact contMDiffOn_complex_mul (K.contMDiff_left.comp contMDiff_snd).contMDiffOn
      (h1.contMDiff.comp contMDiff_fst).contMDiffOn
  ne_zero := by
    refine Fin.forall_fin_two.2 ⟨fun p hp => mul_ne_zero ?_ ?_, fun p _ => ?_⟩
    · exact norm_ne_zero_iff.1 (K.norm_left p.2 ▸ one_ne_zero)
    · exact Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (hp.2 i)
    · exact norm_ne_zero_iff.1 (K.norm_right p.2 ▸ one_ne_zero)

/-- **The covering of the product of the surface and a disc with holes.** -/
def disc : Piece (Fin 2 → ℤˣ) pairTwist :=
  (K.isLabelling_disc c).piece finrank_neck K.isLocalFrameOn

/-- The projection of the covering. -/
def discBase : K.disc c → ℂ × K := (K.isLabelling_disc c).base finrank_neck K.isLocalFrameOn

/-- The conjugate of the coordinate in the disc. -/
def discPlane (x : K.disc c) : ℂ := conj (K.discBase c x).1

theorem isPlaneMap_discPlane :
    IsPlaneMap (K.discPlane c) univ {z | ‖z‖ < 1 ∧ ∀ i, z ≠ c i} where
  isOpen := isOpen_univ
  smul_mem _ _ _ := trivial
  apply_smul g x _ := congrArg (fun p : ℂ × K => conj p.1) (IsLabelling.base_smul g x)
  contMDiffOn := (Complex.conjCLE.contDiff.contMDiff.comp
    (contMDiff_fst.comp IsLabelling.contMDiff_base)).contMDiffOn
  isCompact {C} hC hCD := by
    have h1 : {x | x ∈ univ ∧ K.discPlane c x ∈ C} =
        K.discBase c ⁻¹' ((conj '' C) ×ˢ (univ : Set K)) := by
      ext x
      refine ⟨fun hx => ⟨⟨_, hx.2, Complex.conj_conj _⟩, trivial⟩, ?_⟩
      rintro ⟨⟨z, hz, hzx⟩, -⟩
      refine ⟨trivial, ?_⟩
      rwa [discPlane, ← hzx, Complex.conj_conj]
    rw [h1]
    refine IsLabelling.isCompact_preimage_base ((hC.image Complex.continuous_conj).prod
      isCompact_univ) ?_
    rintro ⟨_, s⟩ ⟨⟨z, hz, rfl⟩, -⟩
    obtain ⟨h2, h3⟩ := hCD hz
    refine ⟨(Complex.norm_conj z).trans_lt h2, fun i (h : conj z = c i) => h3 i ?_⟩
    rw [← Complex.conj_conj z, h, Complex.conj_ofReal]

theorem slotTime_mem_disc (i : ℕ) :
    -(slotTime i * Complex.I) ∈ {z : ℂ | ‖z‖ < 1 ∧ ∀ i, z ≠ c i} := by
  have h1 := slotTime_mem i
  refine ⟨?_, fun j h => ?_⟩
  · rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg h1.1.le]
    exact h1.2
  · have h2 := congrArg Complex.im h
    simp at h2
    exact h1.1.ne' h2

variable {K c}

/-- The places of `k` parallel copies of the surface, on one side of the diameter. -/
def discPlaces {X : TwistedSpace} {j : K.disc c → X.toPiece} (hj : Piece.IsPart j) (k : ℕ) :
    List (Place X.toPiece) :=
  (List.range k).map fun i => ((K.isPlaneMap_discPlane c).place (slotTime_mem_disc c i)).map hj

variable (K c)

/-- **The twisted space `X` contains the covering**: the orientation and the spin structure are
those of `X`, and up to a homotopy the complex structure of `X` is that of the product of the plane
and the surface. -/
structure IsDiscIn (X : TwistedSpace) (j : K.disc c → X.toPiece) : Prop where
  isPart : Piece.IsPart j
  carriesField : Piece.CarriesField j (fun x => normalField K.normal (K.discBase c x).2)
    X.complexField

/-- **The surface is visible in a disc with holes**: the covering is contained in a twisted space
whose numbers with insertions at parallel copies of the surface, and further ones which do not meet
the covering, grow as fast as the complexity allows. -/
def IsDiscVisible (n : Counting) (α : ℝ) : Prop :=
  ∃ (X : TwistedSpace) (j : K.disc c → X.toPiece) (hj : K.IsDiscIn c X j)
    (l : List (Place X.toPiece)), X.IsConnected ∧ IsSeparated l ∧
      (∀ p ∈ l, Disjoint p.zeros (range j)) ∧
        HasGrowth (α * K.complexity / 2) fun k => n X (discPlaces hj.isPart k ++ l)

end FurtherProofs.PropertyP.SurfaceNeck
