/-
Finitely many labelled pieces of each kind in the group of a closed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.FinitePieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.ExceptionalFinite
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.FlatsMeet
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.FramedFinite

/-!
# Finitely many labelled pieces

A group acts on a tree of tori whose vertices are hyperbolic, Seifert or Klein, no two neighbours
Klein.  Then it has finitely many labelled pieces of each kind up to conjugation.

## Main results

* `UniversalPairing.isFiniteAt_markedRigidPieces`, `UniversalPairing.isFiniteAt_framedDarts`,
  `UniversalPairing.isFiniteAt_exceptionalFibres`, `UniversalPairing.isFiniteAt_framedTori`: the
  four kinds.
* `UniversalPairing.PieceKind.isFiniteAt`: all kinds.
-/

open Function SimpleGraph MulAction

namespace UniversalPairing

variable {Γ V : Type} [Group Γ] [MulAction Γ V] {T : SimpleGraph V} (hT : IsTorusTree Γ T)
  (hV : ∀ v, IsLatticeVertex Γ T v ∨ (∃ t : Γ, IsSeifertVertex T v t) ∨ IsKleinVertex Γ T v)
  (hKK : ∀ ⦃v w⦄, T.Adj v w → IsKleinVertex Γ T v → ¬ IsKleinVertex Γ T w)
include hT

section Darts

include hV hKK

/-- Finitely many classes of fibres meet a commutative subgroup of the group of a hyperbolic
vertex. -/
theorem finite_fibres_meets_of_le {v : V} (hv : IsLatticeVertex Γ T v) {K : Subgroup Γ}
    (hKv : K ≤ stabilizer Γ v) (hcomm : ∀ g ∈ K, ∀ h ∈ K, Commute g h) :
    {c | (∃ u t, IsSeifertVertex T u t ∧ c = PowerClass.mk t) ∧ c.Meets K}.Finite := by
  -- a member of a class that fixes an edge at the vertex
  have key : ∀ c, (∃ u t, IsSeifertVertex T u t ∧ c = PowerClass.mk t) → c.Meets K →
      ∃ g ∈ K, g ≠ 1 ∧ PowerClass.mk g = c ∧ ∃ a, T.Adj v a ∧ g • a = a := by
    rintro _ ⟨u, t, hu, rfl⟩ hm
    obtain ⟨g, ⟨hgK, hgu⟩, hg⟩ := hm.exists_mem_inf (L := stabilizer Γ u) ⟨t, hu.smul_eq, rfl⟩
    have hvu : v ≠ u := by
      rintro rfl
      exact hv.isEmpty_fibreClass.false hu.exists_fibreClass.choose
    obtain ⟨a, ha, -, hfix⟩ := hT.exists_adj hvu
    refine ⟨g, hgK, ?_, hg, a, ha, hfix g (hKv hgK) hgu⟩
    rintro rfl
    exact hT.mk_ne_mk_one hu.ne_one hg.symm
  rcases Set.eq_empty_or_nonempty {c | (∃ u t, IsSeifertVertex T u t ∧ c = PowerClass.mk t) ∧
    c.Meets K} with h | ⟨c, hc, hcK⟩
  · rw [h]
    exact Set.finite_empty
  obtain ⟨g, hg, hg1, -, a, ha, hga⟩ := key c hc hcK
  refine (finite_fibres_meets hV hT hKK ha).subset fun d ⟨hd, hdK⟩ => ⟨hd, ?_⟩
  obtain ⟨h, hh, hh1, hhd, b, hb, hhb⟩ := key d hd hdK
  have hhv : h • v = v := hKv hh
  refine ⟨h, ⟨hhv, ?_⟩, hhd⟩
  refine (hv.eq_of_smul_eq ha (w' := h • a) ?_ hg1 (hKv hg) hga ?_).symm
  · have := hT.smul_adj h ha
    rwa [hhv] at this
  · rw [smul_smul, (hcomm g hg h hh).eq, mul_smul, hga]

omit hT hV hKK in
/-- Finitely many marks are at a subgroup that finitely many fibre classes meet. -/
theorem finite_isAt {K : Subgroup Γ} (h : {c : PowerClass Γ | IsFibreClass c ∧ c.Meets K}.Finite) :
    {w : Mark Γ | w.IsAt K}.Finite := by
  let f : Mark Γ → Option (PowerClass Γ)
    | .fibre c _ => some c
    | _ => none
  refine Set.Finite.of_injOn (f := f) (t := insert none (some '' _)) (fun w hw => ?_)
    (fun w hw w' hw' e => ?_) ((h.image _).insert _)
  · match w, hw with
    | .fibre c hc, hw => exact .inr ⟨c, ⟨hc, hw⟩, rfl⟩
    | .torus _ _, _ => exact .inl rfl
  · match w, w', hw, hw', e with
    | .fibre c hc, .fibre d hd, _, _, e =>
      obtain rfl : c = d := Option.some.inj e
      rfl
    | .torus _ _, .torus _ _, rfl, rfl, _ => rfl

end Darts

variable {Q : Type} [Group Q] (hQ : IsLatticeGroup Q)

include hV hQ in
/-- The isomorphisms of a lattice group with solid pieces are finitely many up to conjugation. -/
theorem exists_finite_isSolidPiece : ∃ F : Set (Q →* Γ), F.Finite ∧ ∀ θ : Q →* Γ, Injective θ →
    IsSolidPiece θ.range → ∃ g : Γ, (MulAut.conj g).toMonoidHom.comp θ ∈ F := by
  have := hT.finite_quotient
  choose F hF hF' using fun v : V => hQ.exists_finite_range_eq (stabilizer Γ v)
  refine ⟨⋃ q : orbitRel.Quotient Γ V, F q.out, Set.finite_iUnion fun q => hF _, fun θ hθ h => ?_⟩
  obtain ⟨v, -, hv⟩ := (hT.isSolidPiece_iff hV).1 h
  obtain ⟨g, hg⟩ : ∃ g : Γ, g • v = (Quotient.mk (orbitRel Γ V) v).out :=
    orbitRel_apply.1 (Quotient.mk_out v)
  obtain ⟨h, hh⟩ := hF' (g • v) ((MulAut.conj g).toMonoidHom.comp θ)
    ((MulAut.conj g).injective.comp hθ)
    (by rw [MonoidHom.range_comp, ← hv, stabilizer_smul_eq_stabilizer_map_conj])
  rw [hg] at hh
  refine ⟨h * g, Set.mem_iUnion.2 ⟨Quotient.mk _ v, ?_⟩⟩
  rwa [map_mul]

omit hT in
/-- Two marks in finite sets. -/
theorem finite_pairs {A B : Set (Mark Γ)} (hA : A.Finite) (hB : B.Finite) :
    {m : Bool → Mark Γ | m false ∈ A ∧ m true ∈ B}.Finite :=
  (Set.Finite.pi' (t := fun o => cond o B A) fun o => by cases o <;> assumption).subset
    fun m hm o => by cases o; exacts [hm.1, hm.2]

omit hT in
/-- There is one mark for a solid piece. -/
theorem finite_isRigid (K : Subgroup Γ) : {v : Mark Γ | v.IsRigid K}.Finite :=
  Set.Subsingleton.finite fun _ ⟨_, hv⟩ _ ⟨_, hw⟩ => hv.trans hw.symm

omit hT in
/-- There is one mark for a fibre. -/
theorem finite_isFibre (h : Γ) : {v : Mark Γ | v.IsFibre h}.Finite :=
  Set.Subsingleton.finite fun _ ⟨_, hv⟩ _ ⟨_, hw⟩ => hv.trans hw.symm

include hV hQ in
/-- **Finitely many marked rigid pieces up to conjugation.** -/
theorem isFiniteAt_markedRigidPieces : (markedRigidPieces Q).IsFiniteAt Γ := by
  obtain ⟨F, hF, hF'⟩ := exists_finite_isSolidPiece hT hV hQ
  refine GroupSet.isFiniteAt_of_hom (fun a => a.1.1) (fun a => a.1.2) Subtype.val_injective
    (fun _ _ => rfl) hF (fun a => hF' _ a.2.1.1 a.2.2.1.1) fun θ => ?_
  refine (finite_pairs (finite_isRigid θ.range) (finite_isRigid θ.range)).subset ?_
  rintro _ ⟨a, rfl, rfl⟩
  exact a.2.2

include hV hKK hQ in
/-- **Finitely many framed darts up to conjugation.** -/
theorem isFiniteAt_framedDarts {T₀ : Subgroup Q} (hT₀ : IsFlat T₀) :
    (framedDarts T₀).IsFiniteAt Γ := by
  obtain ⟨F, hF, hF'⟩ := exists_finite_isSolidPiece hT hV hQ
  refine GroupSet.isFiniteAt_of_hom (fun a => a.1.1) (fun a => a.1.2) Subtype.val_injective
    (fun _ _ => rfl) hF (fun a => hF' _ a.2.1.1.1 a.2.1.2.1) fun θ => ?_
  by_cases hθ : IsSolidPiece θ.range
  · obtain ⟨v, hv, e⟩ := (hT.isSolidPiece_iff hV).1 hθ
    refine (finite_pairs (finite_isRigid θ.range) (finite_isAt ((finite_fibres_meets_of_le hT hV hKK
      hv (K := T₀.map θ) ?_ ?_).subset fun c hc =>
        ⟨(hT.isFibreClass_iff hV hKK).1 hc.1, hc.2⟩))).subset ?_
    · rw [e]
      exact Subgroup.map_le_range θ T₀
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact Commute.map (hT₀.centralizer_eq.ge hy x hx) θ
    · rintro _ ⟨a, rfl, rfl⟩
      exact ⟨a.2.1.2, a.2.2⟩
  · refine Set.finite_empty.subset ?_
    rintro _ ⟨a, rfl, rfl⟩
    exact hθ a.2.1.2.1

include hV hKK in
/-- **Finitely many exceptional fibres up to conjugation.** -/
theorem isFiniteAt_exceptionalFibres : exceptionalFibres.IsFiniteAt Γ := by
  obtain ⟨F, hF, hF'⟩ := exists_finite_isExceptionalMarking hT hV
    (fun c hc => (hT.isFibreClass_iff hV hKK).1 hc) fun g c hc => hc.smul g
  refine GroupSet.isFiniteAt_of_hom (fun a => a.1.1) (fun a => a.1.2) Subtype.val_injective
    (fun _ _ => rfl) hF (fun a => hF' _ a.2.1) fun θ => ?_
  refine (finite_pairs (finite_isFibre (θ (.ofAdd 1))) (finite_isFibre (θ (.ofAdd 1)))).subset ?_
  rintro _ ⟨a, rfl, rfl⟩
  exact a.2.2

include hV hKK in
/-- **Finitely many framed tori up to conjugation.** -/
theorem isFiniteAt_framedTori (a b : ℤ) : (framedTori a b).IsFiniteAt Γ := by
  obtain ⟨F, hF, hF'⟩ := exists_finite_isTorusMarking hT hV hKK
    (fun c hc => (hT.isFibreClass_iff hV hKK).1 hc) (fun g c hc => hc.smul g) a b
  refine GroupSet.isFiniteAt_of_hom (fun a => a.1.1) (fun a => a.1.2) Subtype.val_injective
    (fun _ _ => rfl) hF (fun a => hF' _ a.2.1) fun θ => ?_
  refine (finite_pairs (finite_isFibre (θ (.ofAdd (1, 0))))
    (finite_isFibre (θ (.ofAdd (a, b))))).subset ?_
  rintro _ ⟨a, rfl, rfl⟩
  exact a.2.2

include hV hKK in
/-- **Finitely many pieces of each kind up to conjugation.** -/
theorem PieceKind.isFiniteAt (k : PieceKind) : k.pieces.IsFiniteAt Γ := by
  cases k with
  | rigid Q hQ => exact isFiniteAt_markedRigidPieces (Q := Q) hT hV hQ
  | dart Q hQ T₀ hT₀ => exact isFiniteAt_framedDarts hT hV hKK hQ hT₀
  | fibre => exact isFiniteAt_exceptionalFibres hT hV hKK
  | torus a b => exact isFiniteAt_framedTori hT hV hKK a b

end UniversalPairing
