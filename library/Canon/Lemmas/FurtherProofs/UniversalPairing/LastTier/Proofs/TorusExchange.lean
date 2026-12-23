/-
The exchange of one part of a union for framed tori.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.NearPieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.SolidExchange
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.UnionPartTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.TamePieces

/-!
# Framed tori of a union

A framed torus is a pair of commuting elements with different fibre classes, which generate what
keeps both classes.  Two unions with a common part have a common subgroup over this part.  If both
classes come from the part, then the torus comes from this subgroup, which contains everything that
moves the two classes to marks of the part.  So the framed tori of the two unions with marks from
the common part correspond, and the first part of a union can be exchanged for framed tori.

## Main results

* `UniversalPairing.UnionMarks.HasCommonParts.isComparable`: the kinds of pieces that can be
  compared are all but the exceptional fibres.
-/

open Function Set BordismB MulAction

noncomputable section

namespace UniversalPairing

/-- The fibres of a mark have one class. -/
theorem Mark.IsFibre.mk_eq {Γ : Type} [Group Γ] {t u : Γ} {w : Mark Γ} (ht : w.IsFibre t)
    (hu : w.IsFibre u) : PowerClass.mk t = .mk u :=
  Mark.fibre.inj (ht.choose_spec.symm.trans hu.choose_spec)

/-- A fibre class is kept by its stabiliser. -/
theorem Mark.IsFibre.map_conj_eq_of_mem {Γ : Type} [Group Γ] {t g : Γ} {w : Mark Γ}
    (hw : w.IsFibre t) (hg : g ∈ stabilizer Γ (PowerClass.mk t)) :
    w.map (MulAut.conj g) = w := by
  obtain ⟨_, h1⟩ := hw.map (MulAut.conj g)
  obtain ⟨_, h2⟩ := hw
  rw [h1, h2]
  simp only [Mark.fibre.injEq]
  exact hg

variable {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S} {J : Type}
  {M : ConnectedComponents S.carrier → Type} {s t : J → ConnectedComponents S.carrier}
  {W : ∀ x, BasedMarks (A x) (Fin 3) M s t} (U : UnionMarks marks W)

namespace UnionMarks

section Pair

variable {x : Bool} {X X' : ClosedOrientedManifold 3} {i : C((A x).carrier, X.carrier)}
  {i' : C((A x).carrier, X'.carrier)} (hi : IsPart A x i) (hi' : IsPart A x i') {H : Type} [Group H]

/-- **Framed tori with marks from a common part** that come from one homomorphism. -/
def TorusRel {a b : ℤ} (f : H →* FundamentalGroup X.carrier (i (W x).base))
    (f' : H →* FundamentalGroup X'.carrier (i' (W x).base))
    (p : (framedTori a b).Pt (FundamentalGroup X.carrier (i (W x).base)))
    (p' : (framedTori a b).Pt (FundamentalGroup X'.carrier (i' (W x).base))) : Prop :=
  (∃ η : Multiplicative (ℤ × ℤ) →* H, f.comp η = p.1.1 ∧ f'.comp η = p'.1.1) ∧
    ∃ w : Bool → (W x).Pt, ∀ o, p.1.2 o = U.mark hi (w o) ∧ p'.1.2 o = U.mark hi' (w o)

variable {U hi hi'} {f : H →* FundamentalGroup X.carrier (i (W x).base)}
  {f' : H →* FundamentalGroup X'.carrier (i' (W x).base)} {a b : ℤ}

theorem flip_torusRel :
    flip (U.TorusRel hi hi' (a := a) (b := b) f f') = U.TorusRel hi' hi f' f := by
  funext p' p
  exact propext (and_congr (exists_congr fun η => and_comm)
    (exists_congr fun w => forall_congr' fun o => and_comm))

/-- What keeps the two classes of a framed torus with marks from the part is in the subgroup. -/
theorem KeepsPairs.inf_le (h : U.KeepsPairs hi f)
    {p q : FundamentalGroup X.carrier (i (W x).base)} {v w : (W x).Pt} (hpq : Commute p q)
    (hne : v ≠ w) (hv : (U.mark hi v).IsFibre p) (hw : (U.mark hi w).IsFibre q) :
    stabilizer _ (PowerClass.mk p) ⊓ stabilizer _ (PowerClass.mk q) ≤ f.range := fun _ hg =>
  h hv hw hpq hne (hv.map_conj_eq_of_mem hg.1) (hw.map_conj_eq_of_mem hg.2)

/-- **The framed tori of two unions with marks from a common part** correspond. -/
theorem IsCommonPart.isPieceExchange_framedTori (h : U.IsCommonPart hi hi' f f')
    (hm : U.KeepsPairs hi f) (hm' : U.KeepsPairs hi' f') (hinj : Injective (U.mark hi)) :
    U.IsPieceExchange (framedTori a b) hi hi' (U.TorusRel hi hi' f f') := by
  obtain ⟨_, _, _, _, hf⟩ := h.exists_isVertexMap
  obtain ⟨_, _, _, _, hf'⟩ := h.exists_isVertexMap'
  obtain ⟨k, hk, hk'⟩ := h.exists_comp_eq
  have agree {v : (W x).Pt} {t} (hv : (U.mark hi v).IsFibre t) :
      (U.mark hi v).Agree f f' (U.mark hi' v) := by
    refine h.agree v (.inl ?_)
    rw [hv.choose_spec]
    trivial
  have conj {G : Type} [Group G] (l : H →* G) (x : H) : l.comp (MulAut.conj x).toMonoidHom =
      (MulAut.conj (l x)).toMonoidHom.comp l := MonoidHom.ext fun y => by simp
  have hcomm {G : Type} [Group G] (τ : Multiplicative (ℤ × ℤ) →* G) (p q) : Commute (τ p) (τ q) :=
    (Commute.all p q).map τ
  exact {
    exists_partner := by
      rintro ⟨⟨τ, v⟩, hτ, hv, hv'⟩ w hw
      obtain rfl : v = fun o => U.mark hi (w o) := funext hw
      replace hv : (U.mark hi (w false)).IsFibre _ := hv
      replace hv' : (U.mark hi (w true)).IsFibre _ := hv'
      have hne : w false ≠ w true := fun e => hτ.ne (hv.mk_eq (e ▸ hv'))
      have hle := hm.inf_le (hcomm τ _ _) hne hv hv'
      obtain ⟨η, rfl⟩ := exists_comp_eq_of_range_le hf.injective (hτ.range_eq.trans_le hle)
      have h1 := (agree hv).isFibre hf.injective hv
      have h2 := (agree hv').isFibre hf.injective hv'
      have h3 := (isTorusMarking_comp_iff_of_le hf.injective hle).1 hτ
      have h4 := (isTorusMarking_comp_iff_of_le hf'.injective (hm'.inf_le (hcomm (f'.comp η) _ _)
        hne h1 h2)).2
          ⟨h3.injective, h1.choose, h2.choose, h3.ne, h3.range_eq⟩
      exact ⟨⟨(f'.comp η, fun o => U.mark hi' (w o)), h4, h1, h2⟩, ⟨η, rfl, rfl⟩, w,
        fun o => ⟨rfl, rfl⟩⟩
    eq := by
      rintro p p' r' ⟨⟨η, h1, h2⟩, w, hw⟩ ⟨⟨η', h1', h2'⟩, w', hw'⟩
      obtain rfl : η = η' := MonoidHom.ext fun x =>
        hf.injective (DFunLike.congr_fun (h1.trans h1'.symm) x)
      refine Subtype.ext (Prod.ext (h2.symm.trans h2') (funext fun o => ?_))
      rw [(hw o).2, (hw' o).2, hinj ((hw o).1.symm.trans (hw' o).1)]
    op_eq := by
      rintro p p' ⟨-, w, hw⟩ o v hv
      exact (hw o).2.trans (congrArg _ (hinj ((hw o).1.symm.trans hv)))
    val_eq := by
      rintro p p' ⟨⟨η, h1, h2⟩, -⟩ q v hv
      have e : η q = k v := hf.injective ((DFunLike.congr_fun h1 q).trans
        (hv.trans (DFunLike.congr_fun hk v).symm))
      exact (DFunLike.congr_fun h2 q).symm.trans
        ((congrArg f' e).trans (DFunLike.congr_fun hk' v))
    map_conj := by
      rintro p p' ⟨⟨η, h1, h2⟩, w, hw⟩ g
      refine ⟨⟨(MulAut.conj (k g)).toMonoidHom.comp η, ?_, ?_⟩, fun o => g • w o, fun o => ?_⟩
      · rw [← hk, ← MonoidHom.comp_assoc, conj, MonoidHom.comp_assoc, h1]
        rfl
      · rw [← hk', ← MonoidHom.comp_assoc, conj, MonoidHom.comp_assoc, h2]
        rfl
      · rw [U.mark_smul, U.mark_smul, ← (hw o).1, ← (hw o).2]
        exact ⟨rfl, rfl⟩
    exists_conj := by
      rintro p p' r r' ⟨⟨η, h1, h2⟩, w, hw⟩ ⟨⟨η', h1', h2'⟩, w', hw'⟩ g rfl
      have hmark : ∀ o, (U.mark hi (w o)).map (MulAut.conj g) = U.mark hi (w' o) := fun o => by
        rw [← (hw o).1, ← (hw' o).1]
        rfl
      have h3 : (U.mark hi (w false)).IsFibre _ := (hw false).1 ▸ p.2.2.1
      have h4 : (U.mark hi (w true)).IsFibre _ := (hw true).1 ▸ p.2.2.2
      obtain ⟨x, rfl⟩ := hm h3 h4 (hcomm p.1.1 _ _)
        (fun e => p.2.1.ne (h3.mk_eq (e ▸ h4))) (hmark _) (hmark _)
      refine ⟨f' x, Subtype.ext (Prod.ext ?_ (funext fun o => ?_))⟩
      · have he : η' = (MulAut.conj x).toMonoidHom.comp η := MonoidHom.ext fun q => by
          refine hf.injective ((DFunLike.congr_fun h1' q).trans ?_)
          change f x * p.1.1 q * (f x)⁻¹ = f (x * η q * x⁻¹)
          rw [← h1, map_mul, map_mul, map_inv]
          rfl
        rw [← h2', he, ← MonoidHom.comp_assoc, conj, MonoidHom.comp_assoc, h2]
        rfl
      · obtain ⟨q, hq⟩ : ∃ q, (U.mark hi (w o)).IsFibre q := by
          cases o
          exacts [⟨_, h3⟩, ⟨_, h4⟩]
        change (p'.1.2 o).map _ = r'.1.2 o
        rw [(hw o).2, (hw' o).2]
        exact (hmark o ▸ (agree hq).map_conj x).unique hf.injective (agree (hmark o ▸ hq.map _)) }

end Pair

variable {U} (hU : U.HasCommonParts)
  (hpair : ∀ {x X i} (hi : IsPart A x (X := X) i) {H : Type} [Group H]
    {f : H →* FundamentalGroup X.carrier (i (W x).base)} {k},
    (∃ (V : Type) (_ : MulAction (FundamentalGroup X.carrier (i (W x).base)) V)
      (T : SimpleGraph V) (v : V), IsVertexMap T v f) →
        f.comp k = FundamentalGroup.map i (W x).base → U.KeepsPairs hi f)
include hU hpair

/-- **Framed tori can be compared**, if the vertex groups over a part keep its pairs of marks. -/
theorem HasCommonParts.isComparable_framedTori (a b : ℤ) : U.IsComparable (framedTori a b) := by
  have keep : ∀ {Γ : Type} [Group Γ] (p : (framedTori a b).Pt Γ) (q : Multiplicative (ℤ × ℤ))
      (o : Bool), (p.1.2 o).map (MulAut.conj (p.1.1 q)) = p.1.2 o := fun p q o => by
    have hcomm : ∀ q', Commute (p.1.1 q) (p.1.1 q') := fun q' => (Commute.all q q').map p.1.1
    cases o
    exacts [p.2.2.1.map_conj_eq (hcomm _), p.2.2.2.map_conj_eq (hcomm _)]
  refine ⟨keep, fun T p => ?_, fun {x X X' i i' hi hi' H _ f f'} h => ?_⟩
  · have hat : (p.1.2 true).IsAt p.1.1.range := by
      obtain ⟨_, hp⟩ := p.2.2.2
      rw [hp]
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    obtain ⟨v, h1, h2⟩ := T.exists_mem_live hU.mem_range_mark (v := p.1.2 false) hat
      (by rintro _ ⟨q, rfl⟩; exact keep p q _) (by rintro _ ⟨q, rfl⟩; exact keep p q _)
    exact ⟨v, fun o => by cases o <;> assumption⟩
  · obtain ⟨k, hk, hk'⟩ := h.exists_comp_eq
    have h1 : U.KeepsPairs hi f := hpair hi h.exists_isVertexMap hk
    have h2 : U.KeepsPairs hi' f' := hpair hi' h.exists_isVertexMap' hk'
    refine ⟨_, h.isPieceExchange_framedTori h1 h2 (hU.injective_mark hi), ?_, ?_⟩
    · rw [flip_torusRel]
      exact h.symm.isPieceExchange_framedTori h2 h1 (hU.injective_mark hi')
    · rintro _ _ ⟨⟨η, h1, h2⟩, -⟩ q
      exact ⟨η q, DFunLike.congr_fun h1 q, DFunLike.congr_fun h2 q⟩

/-- **All kinds of pieces but exceptional fibres can be compared.** -/
theorem HasCommonParts.isComparable {k : PieceKind} (hk : k ≠ .fibre) :
    U.IsComparable k.pieces := by
  cases k with
  | rigid Q => exact hU.isComparable_markedRigidPieces (Q := Q)
  | dart _ _ _ hT => exact hU.isComparable_framedDarts hT
  | fibre => exact (hk rfl).elim
  | torus a b => exact hU.isComparable_framedTori hpair a b

end UnionMarks

end UniversalPairing
