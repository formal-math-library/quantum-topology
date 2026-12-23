import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Pullback
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PullbackHomomorphism

/-!
# Data pull back along homomorphisms of supergroups

The group of the data of a cocycle and the supergroup are extensions of one group by `ℤ/2`. So a
homomorphism of supergroups, which need not be injective, gives a homomorphism from an extension of
the quotient of its source to the group of the data, and the data pulled back along it belong to the
cocycle pulled back.

## Main results

* `FurtherProofs.EmergentFermions.Matches.exists_hom`
-/

open HigherFusion StatementNotions StatementNotions.Supercocycle

namespace FurtherProofs.EmergentFermions

theorem CentralInvolution.mk_eq_mk_iff {K : Type} [Group K] (c : CentralInvolution K) {k l : K} :
    (k : K ⧸ c.powers) = l ↔ c.Congruent k l := by
  rw [eq_comm, QuotientGroup.eq]
  refine exists_congr fun e => ?_
  rw [c.shift_eq e l]
  exact ⟨fun h => (mul_eq_of_eq_inv_mul h).symm, fun h => eq_inv_mul_of_mul_eq h.symm⟩

variable {S T : FiniteSupergroup.{0}}

/-- **Data pull back along homomorphisms of supergroups.** -/
theorem Matches.exists_hom {y : Supersimplex T.carrier} (hy : IsInvariant (move T) y)
    {d : FermionDatum} (h : Matches y d.cochain d.scalar) (f : FiniteSupergroup.Hom S T) :
    ∃ d' : FermionDatum, Nonempty (d'.Hom d) ∧
      Matches (Supersimplex.pullback f.1 y) d'.cochain d'.scalar := by
  obtain ⟨p, i, hp, h⟩ := h
  have hq (q : S.carrier ⧸ (superInvolution S).powers) : (q.out : S.carrier ⧸ _) = q := q.out_eq
  have hf := CentralInvolution.map_shift (c := superInvolution S) (c' := superInvolution T) f.1 f.2
  -- the fibre product of the quotients
  let π : d.group →* T.carrier ⧸ (superInvolution T).powers :=
    MonoidHom.mk' (fun k => (p k : T.carrier ⧸ (superInvolution T).powers)) fun k l =>
      ((superInvolution T).mk_eq_mk_iff).2 (hp.map_mul k l)
  let ρ : S.carrier ⧸ (superInvolution S).powers →* T.carrier ⧸ (superInvolution T).powers :=
    QuotientGroup.map _ _ f.1 (by
      rintro _ ⟨e, rfl⟩
      exact ⟨e, by rw [hf, map_one]⟩)
  let G := MonoidHom.eqLocus (π.comp (.fst _ (S.carrier ⧸ (superInvolution S).powers)))
    (ρ.comp (.snd d.group _))
  have hG (g : G) : (superInvolution T).Congruent (p g.1.1) (f.1 g.1.2.out) := by
    refine ((superInvolution T).mk_eq_mk_iff).1 (g.2.trans ?_)
    exact congrArg ρ (hq _).symm
  let c : CentralInvolution G :=
    { elt := ⟨(d.involution.elt, 1), ((superInvolution T).mk_eq_mk_iff).2
        ((hp.congruent_iff.2 .elt_one).trans
          (hp.congruent_one.trans (.of_eq (map_one f.1).symm)))⟩
      mul_self := Subtype.ext (Prod.ext d.involution.mul_self (one_mul 1))
      comm := fun k => Subtype.ext (Prod.ext (d.involution.comm _) ((mul_one _).trans
        (one_mul _).symm)) }
  have hc : c.elt ≠ 1 := fun h => d.ne_one (congrArg (fun g : G => g.1.1) h)
  let φ : G →* d.group := (MonoidHom.fst _ _).comp G.subtype
  have h₄ (e : ZMod 2) (g : G) : (c.shift e g).1.1 = d.involution.shift e g.1.1 := by
    obtain rfl | rfl := bit_cases e
    · rw [c.shift_zero, CentralInvolution.shift_zero]
    · rw [c.shift_one, CentralInvolution.shift_one]
      rfl
  have h₃ (e : ZMod 2) (g : G) : (c.shift e g).1.2 = g.1.2 := by
    obtain rfl | rfl := bit_cases e
    · rw [c.shift_zero]
    · rw [c.shift_one]
      exact one_mul _
  refine ⟨d.pullback hc φ rfl, ⟨d.pullbackHom hc φ rfl⟩, fun g => g.1.2.out, i ∘ φ,
    ⟨fun g g' => ?_, fun {g g'} => ?_, fun a => ?_⟩, ?_⟩
  · rw [← CentralInvolution.mk_eq_mk_iff, QuotientGroup.mk_mul, hq, hq, hq]
    rfl
  · rw [← CentralInvolution.mk_eq_mk_iff, hq, hq]
    refine ⟨fun h₂ => ?_, fun h => ?_⟩
    · have h := hG g
      rw [h₂] at h
      obtain ⟨e, h₁⟩ := hp.congruent_iff.1 (h.trans (hG g').symm)
      exact ⟨e, Subtype.ext (Prod.ext (h₁.trans (h₄ e g').symm) (h₂.trans (h₃ e g').symm))⟩
    · obtain ⟨e, rfl⟩ := h
      exact h₃ e g'
  · obtain ⟨k, hk⟩ := hp.exists_congruent (f.1 a)
    exact ⟨⟨(k, a), ((superInvolution T).mk_eq_mk_iff).2 hk⟩,
      ((superInvolution S).mk_eq_mk_iff).1 (hq _)⟩
  · obtain ⟨r, hr⟩ := hy.exists_pullback_eq hG
    refine (h.pullback φ rfl).congr ?_ (congrArg (fun z : Supersimplex G => z.majorana) hr :).symm
      (congrArg (fun z : Supersimplex G => z.fermion) hr :).symm
      (congrArg (fun z : Supersimplex G => z.phase) hr :).symm
    refine Eq.trans ?_ (congrArg (fun z : Supersimplex G => twist z.parity) hr).symm
    exact (Supersimplex.twist_add _ _).symm

end FurtherProofs.EmergentFermions
