/-
Pieces with types know the invariants of Seifert vertices.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Charts
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Kinds
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.SeifertVertices

/-!
# Pieces with types at Seifert vertices

Two groups act on trees of tori and map to the groups of closed manifolds.  For every type there is
a kind of pieces whose images have this type.  Let some Seifert vertices be the vertices of the
fibre classes of the closed manifolds, and let a piece at a torus of such a vertex of the second
tree see its class.  Then the pieces with the type of this class know the invariants of all these
vertices.

## Main definitions

* `UniversalPairing.HasTypes`: the pieces of one kind, sorted by their types.

## Main results

* `UniversalPairing.HasTypes.hasTypedPiece`: a piece that knows the invariants of the vertices.
-/

open Function MulAction LowDimensionalTopology.SeifertBordered

namespace UniversalPairing

variable {Λ : Type*} {Q P P' : Λ → Type} {C X Y Γ Γ' W W' : Type} {V V' : Type*} [Group X]
  [Group Y] [Group Γ] [Group Γ'] [MulAction X W] [MulAction Y W'] [∀ l, MulAction X (P l)]
  [∀ l, MulAction Y (P' l)] [MulAction X V] [MulAction Y V']
  {A : PieceMarking (fun _ : Λ => Bool) Q C X W P}
  {B : PieceMarking (fun _ : Λ => Bool) Q C Y W' P'} {f : X →* Γ} {f' : Y →* Γ'}
  {F : W → X → Prop} {F' : W' → Y → Prop} {l : Λ}

variable (A B f f' F F' l) in
/-- **The pieces of the kind `l` have types**: for every type there is a kind of pieces which have
this type on the first side, and the pieces of the kind `l` with this type on the second side are
among them.  The relations `F` and `F'` tell which elements are fibres of a mark. -/
def HasTypes : Prop :=
  ∀ T : SeifertType (Q l), ∃ (l' : Λ) (c : Q l → Q l'),
    (∀ p : P l', F (A.op l' T.mark p) (A.val l' (c T.fibre) p) ∧
      HasSeifertType T.orientable T.genus T.order T.slope (f (A.val l' (c T.fibre) p))
        (f (A.val l' (c T.circle) p))) ∧
    ∀ p : P' l, F' (B.op l T.mark p) (B.val l T.fibre p) →
      HasSeifertType T.orientable T.genus T.order T.slope (f' (B.val l T.fibre p))
        (f' (B.val l T.circle p)) →
      ∃ p' : P' l', (∀ o, B.op l' o p' = B.op l o p) ∧ ∀ q, B.val l' (c q) p' = B.val l q p

variable {T : SimpleGraph V} {T' : SimpleGraph V'} {R : Set V} {ν : V → W} {ν' : V' → W'}
  {v b : V'} {t : Y}

/-- **A piece that knows the invariants of the vertices**, if there is one at a torus of a vertex of
the second tree that sees the class of this vertex. -/
theorem HasTypes.hasTypedPiece (h : HasTypes A B f f' F F' l) (hf : Injective f)
    (hf' : Injective f') (hadj : ∀ (x : X) {a b : V}, T.Adj a b → T.Adj (x • a) (x • b))
    (hadj' : ∀ (y : Y) {a b : V'}, T'.Adj a b → T'.Adj (y • a) (y • b))
    (hR : ∀ v ∈ R, ∃ t, IsSeifertVertex T v t ∧ IsClassVertex T v f (.mk (f t)) ∧
      ∀ x, F (ν v) x → PowerClass.mk x = .mk t)
    (hv : IsSeifertVertex T' v t) (hc : IsClassVertex T' v f' (.mk (f' t))) (ht : F' (ν' v) t)
    (hb : T'.Adj v b) {o : Bool} {p : P' l} (hp : B.op l o p = ν' v)
    (hval : ∀ y : Y, y • v = v → y • b = b → ∃ q, B.val l q p = y) :
    HasTypedPiece A B T T' R ν ν' v := by
  obtain ⟨ε, g, r, n, α, β, e, a, i, s, hL, -, rfl, ha, rfl⟩ := hv.exists_chart_at hadj' hb
  have hg : ε = false → g ≠ 0 := fun h => (hL.crosscap h).ne'
  have hfix : ∀ x ∈ (peripheralSubgroup i : Subgroup (BorderedGroup ε g n α β)),
      ∃ q, B.val l q p = e.symm x := fun x hx =>
    hval _ (e.symm x).2 ((ha.smul_eq_iff i _).2 (by rwa [e.apply_symm_apply]))
  obtain ⟨q, hq⟩ := hfix (fibre ^ (s : ℤ)) (zpow_mem (Subgroup.subset_closure (by simp)) _)
  obtain ⟨q', hq'⟩ := hfix (periph i ^ (s : ℤ) * fibre ^ (0 : ℤ))
    (mem_peripheralSubgroup.2 ⟨s, 0, by simp⟩)
  have key := (hc.hasSeifertType_iff (β := β) hf' hv hadj' hL.two_le hg).2
    ⟨n, e, a, i, s, 0, hL, ha, rfl, rfl⟩
  obtain ⟨l', c, h1, h2⟩ := h ⟨o, q, q', ε, g, r, α, β⟩
  obtain ⟨p', hp', hpv⟩ := h2 p (by rw [hp, hq]; exact ht) (by rw [hq, hq']; exact key)
  refine ⟨l', o, c q, c q', ε, g, r, α, β, fun w hw z hz => ?_, p', n, e, a, i, s, 0, hL, ha,
    (hp' o).trans hp, hq.symm.trans (hpv q).symm, hq'.symm.trans (hpv q').symm⟩
  obtain ⟨t, ht, hcl, hmk⟩ := hR w hw
  obtain ⟨h3, h4⟩ := h1 z
  have h5 := congrArg (PowerClass.map f) (hmk _ (by rw [← hz]; exact h3))
  rw [PowerClass.map_mk, PowerClass.map_mk] at h5
  rw [← h5] at hcl
  obtain ⟨n, e, a, i, s, k, -, h6, h7, h8⟩ :=
    (hcl.hasSeifertType_iff hf ht hadj hL.two_le hg).1 h4
  exact ⟨n, e, a, h6, i, s, k, h7, h8⟩

end UniversalPairing
