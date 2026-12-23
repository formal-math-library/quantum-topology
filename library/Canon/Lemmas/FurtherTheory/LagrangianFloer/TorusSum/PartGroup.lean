/-
The fundamental group of a part of the connected sum.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusSum.Parts
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusSum.VanKampen

/-!
# The fundamental group of a part of the connected sum

The theorem of Seifert and van Kampen for the piece from the three-manifold and a piece from the
thickened torus which meets the ball in a simply connected set.
-/

open Set Topology FundamentalGroup

noncomputable section

namespace FurtherTheory.LagrangianFloer.TorusSum

variable {Y : Type*} [TopologicalSpace Y] [T1Space Y] {b : ℂ × ℝ → Y} {U : Set Y} {J : Set ℝ}

variable {B : Type*} [TopologicalSpace B] {j : C(B, torusPart J)}

/-- **The fundamental group of a part of the connected sum.**  Let `j` be an open piece of the
thickened torus that contains all of it but a part of the ball, and that meets the ball in a simply
connected set.  Then a homomorphism from the fundamental group of the part is the same as one from
that of the piece of the three-manifold and one from that of `j`. -/
theorem existsUnique_monoidHom_part (hb : IsOpenEmbedding b) (h : Fits b U J) (hj : IsOpenEmbedding j)
    (hcov : ∀ q, q ∉ range j → q.1 ∈ range torusBall)
    (hK : IsSimplyConnected {x : ℂ × ℝ | ∃ p, (j p).1 = torusBall x}) [PathConnectedSpace ↥(U \ {b 0})]
    [PathConnectedSpace B] {a : ↥(U \ {b 0})} {c : B}
    (hac : (torusInclusion b U J).comp j c = inclusion b U J a) {H : Type*} [Group H]
    (f : FundamentalGroup _ a →* H) (g : FundamentalGroup _ c →* H) :
    ∃! k : FundamentalGroup _ (inclusion b U J a) →* H,
      k.comp (FundamentalGroup.map (inclusion b U J) a) = f ∧
        k.comp (mapOfEq ((torusInclusion b U J).comp j) hac) = g := by
  have h1 := isOpenEmbedding_inclusion hb h
  have h2 : IsOpenEmbedding ((torusInclusion b U J).comp j) :=
    (isOpenEmbedding_torusInclusion hb h).comp hj
  have h3 : range (inclusion b U J) ∪ range ((torusInclusion b U J).comp j) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨y, hy, hx⟩ | ⟨q, hq, hx⟩ := x.2
    · exact .inl ⟨⟨y, hy, y.2⟩, Subtype.ext hx⟩
    · by_cases hqj : (⟨q.1, q.2, hq⟩ : torusPart J) ∈ range j
      · obtain ⟨p, hp⟩ := hqj
        exact .inr ⟨p, (congrArg (torusInclusion b U J) hp).trans (Subtype.ext hx)⟩
      · obtain ⟨x', hx'⟩ := hcov _ hqj
        have h0 : x' ≠ 0 := fun h0 => q.2 (hx'.symm.trans (congrArg torusBall h0))
        refine .inl ⟨⟨b (evert x'), (h.mem_iff h0).2 (hx' ▸ hq.2), hb.injective.ne (evert_ne_zero h0)⟩,
          Subtype.ext ((inl_evert hb h0).trans (.trans ?_ hx))⟩
        exact congrArg (inr b) (Subtype.ext hx')
  have h4 : IsSimplyConnected (range (inclusion b U J) ∩ range ((torusInclusion b U J).comp j)) := by
    have hT : ∀ x : {x : ℂ × ℝ | ∃ p, (j p).1 = torusBall x}, torusBall x ∈ torusPart J := by
      rintro ⟨x, p, hp⟩
      exact hp ▸ (j p).2
    let φ : {x : ℂ × ℝ | ∃ p, (j p).1 = torusBall x} → part b U J :=
      fun x => torusInclusion b U J ⟨torusBall x, hT x⟩
    have hφ : IsEmbedding φ := (isOpenEmbedding_torusInclusion hb h).isEmbedding.comp
      (.of_comp (isOpenEmbedding_torusBall.continuous.comp continuous_subtype_val |>.subtype_mk _)
        continuous_subtype_val (isOpenEmbedding_torusBall.isEmbedding.comp .subtypeVal))
    have : range (inclusion b U J) ∩ range ((torusInclusion b U J).comp j) = range φ := by
      ext x
      constructor
      · rintro ⟨⟨y, hy⟩, ⟨p, hp⟩⟩
        obtain ⟨x', h1, h2⟩ := ((facts hb).2.2 ⟨y, y.2.2⟩ ⟨j p, (j p).2.1⟩).1
          (congrArg Subtype.val (hy.trans hp.symm))
        have h2' : (j p).1 = torusBall (evert x') := congrArg Subtype.val h2
        exact ⟨⟨evert x', p, h2'⟩, (congrArg (torusInclusion b U J) (Subtype.ext h2'.symm)).trans hp⟩
      · rintro ⟨x', rfl⟩
        have h0 : x'.1 ≠ 0 := fun h0 => (hT x').1 (by rw [h0])
        obtain ⟨p, hp⟩ := x'.2
        exact ⟨⟨⟨b (evert x'), (h.mem_iff h0).2 (hT x').2.2, hb.injective.ne (evert_ne_zero h0)⟩,
          Subtype.ext (inl_evert hb h0)⟩, p, congrArg (torusInclusion b U J) (Subtype.ext hp)⟩
    rw [this]
    exact hφ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.1 hK
  obtain ⟨k, ⟨hk1, hk2⟩, hk⟩ := existsUnique_monoidHom_of_isOpenEmbedding h1 h2 h3 h4 rfl hac f g
  refine ⟨k, ⟨?_, hk2⟩, fun k' hk' => hk k' ⟨?_, hk'.2⟩⟩
  · rw [← hk1]
    exact MonoidHom.ext fun p => congrArg k (mapOfEq_rfl_apply _ p).symm
  · rw [← hk'.1]
    exact MonoidHom.ext fun p => congrArg k' (mapOfEq_rfl_apply _ p)

end FurtherTheory.LagrangianFloer.TorusSum

end
