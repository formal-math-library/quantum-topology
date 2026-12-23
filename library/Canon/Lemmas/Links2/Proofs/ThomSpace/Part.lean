import Canon.CobordismProgram.BaseChange.Proofs.ThomMap
import Canon.CobordismProgram.MadsenTillmann

/-!
# The part of a Thom space over a subset of the base

The proofs use the part of a space of the Madsen–Tillmann spectrum over a subset of the base: the
base point and the vectors over the points of the subset. It is the image of the Thom space of the
restricted bundle, that is, of the space of the official spectrum of the restricted structure, and
for a closed subset it is homeomorphic to it.

## Main definitions

* `Published2.Links.ThomSpace.inclusion`: the inclusion of a subset of the base.
* `Published2.Links.ThomSpace.partHomeomorph`: the part over a closed subset.

## Main results

* `Published2.Links.ThomSpace.range_thomMap_inclusion`: the part over any subset.
-/

open CobordismProgram CobordismProgram.MadsenTillmann Topology Set

noncomputable section

namespace Published2.Links.ThomSpace

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))
  (T : Set X) (n : ℕ)

/-- The inclusion of a subset of the base. -/
abbrev inclusion : C(T, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The spaces of the official spectrum of the restricted structure map injectively to those of the
whole structure. -/
theorem thomMap_inclusion_injective : Function.Injective (thomMap θ (inclusion T) n) := by
  classical
  let key : MadsenTillmann.ThomSpace θ n → Option (X × EuclideanSpace ℝ (Fin n)) :=
    Quot.lift (Sum.elim (fun q => if ‖q.1.2‖ < 1 then some q.1 else none) fun _ => none)
      (by rintro _ _ ⟨q, rfl, rfl, hq⟩; simp [hq])
  have hkey (z : MadsenTillmann.ThomSpace (θ.comp (inclusion T)) n) : z = .base _ n ∨
      ∃ p : Disc (θ.comp (inclusion T)) n, z = .mk _ p ∧
        key (thomMap θ (inclusion T) n z) = some (p.1.1.1, p.1.2) := by
    obtain ⟨p | u, rfl⟩ := Quot.exists_rep z
    · rcases p.2.2.2.lt_or_eq with h | h
      · exact .inr ⟨p, rfl, if_pos h⟩
      · exact .inl (ThomSpace.mk_eq_base _ h)
    · exact .inl rfl
  intro z w h
  have hb : key (thomMap θ (inclusion T) n (.base _ n)) = none := rfl
  have h' := congrArg key h
  rcases hkey z with rfl | ⟨p, rfl, hp⟩ <;> rcases hkey w with rfl | ⟨q, rfl, hq⟩
  · rfl
  · exact nomatch hb.symm.trans (h'.trans hq)
  · exact nomatch hb.symm.trans (h'.symm.trans hp)
  · have e := Option.some.inj (hp.symm.trans (h'.trans hq))
    have e₁ : p.1.1 = q.1.1 := Subtype.ext (congrArg (·.1) e)
    have e₂ : p.1.2 = q.1.2 := congrArg (·.2) e
    exact congrArg _ (Subtype.ext (Prod.ext e₁ e₂))

/-- **The part of a Thom space over a subset `T` of the base is the Thom space over `T`**: the
official space of the restricted structure has it as its image. -/
theorem range_thomMap_inclusion : range (thomMap θ (inclusion T) n) = part θ T n := by
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨z, rfl⟩
    obtain ⟨p | u, rfl⟩ := Quot.exists_rep z
    · exact .inl p.1.1.2
    · trivial
  · obtain ⟨p | u, rfl⟩ := Quot.exists_rep z
    · rcases hz with h | h
      · exact ⟨.mk _ ⟨(⟨p.1.1, h⟩, p.1.2), p.2⟩, rfl⟩
      · exact ⟨.base _ n, (ThomSpace.mk_eq_base θ h).symm⟩
    · exact ⟨.base _ n, rfl⟩

variable {T}

/-- Over a closed subset the disc bundle is closed in the whole disc bundle. -/
theorem isClosedMap_discMap_inclusion (hT : IsClosed T) :
    IsClosedMap (discMap θ (inclusion T) n) := by
  intro K hK
  obtain ⟨K', hK', rfl⟩ := isClosed_induced_iff.1 hK
  have h := (hT.isClosedEmbedding_subtypeVal.isProperMap.prodMap
    (isProperMap_id (X := EuclideanSpace ℝ (Fin n)))).isClosedMap K' hK'
  refine (congrArg IsClosed ?_).mp (h.preimage continuous_subtype_val)
  ext p
  constructor
  · rintro ⟨q, hq, e⟩
    have hp := p.2
    rw [← e] at hp
    exact ⟨⟨q, hp⟩, hq, Subtype.ext e⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.1, hq, rfl⟩

/-- Over a closed subset the Thom space is closed in the whole one, with the same topology. -/
theorem isClosedEmbedding_thomMap_inclusion (hT : IsClosed T) :
    IsClosedEmbedding (thomMap θ (inclusion T) n) := by
  refine .of_continuous_injective_isClosedMap (thomMap θ (inclusion T) n).continuous
    (thomMap_inclusion_injective θ T n) fun C hC => ?_
  refine isQuotientMap_quot_mk.isClosed_preimage.1 (isClosed_sum_iff.2 ⟨?_, isClosed_discrete _⟩)
  have hC' := isClosedMap_discMap_inclusion θ n hT _
    (hC.preimage (continuous_quot_mk.comp continuous_inl))
  have hS : IsClosed {p : Disc θ n | ‖p.1.2‖ = 1 ∧ .base _ n ∈ C} :=
    (isClosed_eq (continuous_norm.comp (continuous_snd.comp continuous_subtype_val))
      continuous_const).inter isClosed_const
  refine (congrArg IsClosed ?_).mp (hC'.union hS)
  ext p
  constructor
  · rintro (⟨q, hq, rfl⟩ | ⟨hp, hb⟩)
    · exact ⟨_, hq, rfl⟩
    · exact ⟨_, hb, (ThomSpace.mk_eq_base θ hp).symm⟩
  · rintro ⟨z, hz, e⟩
    have e' : thomMap θ (inclusion T) n z = .mk θ p := e
    rcases p.2.2.2.lt_or_eq with h | h
    · obtain ⟨q | u, rfl⟩ := Quot.exists_rep z
      · have hq : ‖q.1.2‖ < 1 := (congrArg (radius θ n) e').trans_lt h
        exact .inl ⟨q, hz, congrArg Subtype.val ((isOpenEmbedding_mk n).injective
          (a₁ := ⟨discMap θ (inclusion T) n q, hq⟩) (a₂ := ⟨p, h⟩) e')⟩
      · exact absurd (congrArg (radius θ n) e').symm h.ne
    · have hb : thomMap θ (inclusion T) n z = thomMap θ (inclusion T) n (.base _ n) :=
        e'.trans (ThomSpace.mk_eq_base θ h)
      exact .inr ⟨h, thomMap_inclusion_injective θ T n hb ▸ hz⟩

/-- **The part of a Thom space over a closed subset of the base is homeomorphic to the Thom space
of the restricted bundle**, which is the official space of the restricted structure. -/
def partHomeomorph (hT : IsClosed T) :
    (madsenTillmann (θ.comp (inclusion T))).space n ≃ₜ part θ T n :=
  (isClosedEmbedding_thomMap_inclusion θ n hT).isEmbedding.toHomeomorph.trans
    (.setCongr (range_thomMap_inclusion θ T n))

/-- The homeomorphism keeps the points of the base and the vectors. -/
theorem partHomeomorph_mk (hT : IsClosed T) (p : Disc (θ.comp (inclusion T)) n) :
    (partHomeomorph θ n hT (.mk _ p)).1 = .mk θ ⟨(p.1.1.1, p.1.2), p.2⟩ :=
  rfl

end Published2.Links.ThomSpace
