/-
Compatible families from exact covers at the nodes.
-/
import Canon.Lemmas.GroupTheory.TreeSeparability.Points

/-!
# Compatible families from exact covers

Let a group act on a tree with finitely many orbits of nodes, and let a rule `ker` cut a subgroup
of each edge stabiliser out of two parameters, symmetrically and equivariantly and inside the
second one. Suppose that at each node, for deep enough first and then second parameters, some
normal subgroup of finite index of the stabiliser cuts each edge stabiliser in its `ker`. Common
parameters then give equivariant families of subgroups of finite index of the node stabilisers
that agree on edges and lie inside finitely many prescribed ones.

## Main results

* `SimpleGraph.IsTree.exists_equivariant_extension`
* `SimpleGraph.IsTree.exists_compatible_of_exact`
-/

open MulAction

namespace SimpleGraph.IsTree

variable {G α : Type*} [Group G] [MulAction G α] {T : SimpleGraph α}

/-- An equivariant choice of finite-index subgroups of the stabilisers of the edges at a node. -/
def IsEdgeFamily (G : Type*) [Group G] [MulAction G α] (T : SimpleGraph α) (a : α)
    (F : α → Subgroup G) : Prop :=
  (∀ b, T.Adj a b → F b ≤ stabilizer G a ⊓ stabilizer G b) ∧
    (∀ b, T.Adj a b → (F b).relIndex (stabilizer G a ⊓ stabilizer G b) ≠ 0) ∧
    ∀ h ∈ stabilizer G a, ∀ b, T.Adj a b → ∀ x ∈ F b, h * x * h⁻¹ ∈ F (h • b)

/-- An equivariant family on all pairs of nodes. -/
def IsEquivariant (G : Type*) [Group G] [MulAction G α] (F : α → α → Subgroup G) : Prop :=
  ∀ (g : G) a b, (F (g • a) (g • b)).comap (MulAut.conj g).toMonoidHom = F a b

/-- An equivariant family keeps translated members. -/
theorem IsEquivariant.conj_mem {F : α → α → Subgroup G} (hF : IsEquivariant G F) (g : G)
    {a b : α} {x : G} (hx : x ∈ F a b) : g * x * g⁻¹ ∈ F (g • a) (g • b) := by
  rw [← hF g a b] at hx
  exact hx

/-- An equivariant family is carried to itself by conjugation. -/
theorem IsEquivariant.map_conj {F : α → α → Subgroup G} (hF : IsEquivariant G F) (g : G)
    (a b : α) : (F a b).map (MulAut.conj g).toMonoidHom = F (g • a) (g • b) := by
  rw [← hF g a b]
  exact Subgroup.map_comap_eq_self_of_surjective (MulAut.conj g).surjective _

/-- Conjugation carries the stabiliser of a pair to that of its translate. -/
theorem map_conj_inf_stabilizer (g : G) (a b : α) :
    (stabilizer G a ⊓ stabilizer G b).map (MulAut.conj g).toMonoidHom =
      stabilizer G (g • a) ⊓ stabilizer G (g • b) := by
  rw [stabilizer_smul_eq_stabilizer_map_conj, stabilizer_smul_eq_stabilizer_map_conj,
    Subgroup.map_inf _ _ _ (MulAut.conj g).injective]

/-- **Extension.** Families at representative nodes, invariant under their stabilisers, extend to
an equivariant family. -/
theorem exists_equivariant_extension (P : orbitRel.Quotient G α → α → Subgroup G)
    (hP : ∀ i, ∀ h ∈ stabilizer G (Quotient.out i), ∀ b, ∀ x ∈ P i b,
      h * x * h⁻¹ ∈ P i (h • b)) :
    ∃ F : α → α → Subgroup G, IsEquivariant G F ∧ (∀ i b, F (Quotient.out i) b = P i b) ∧
      ∀ a b, ∃ (g : G) (i : orbitRel.Quotient G α), g • a = i.out ∧
        F a b = (P i (g • b)).comap (MulAut.conj g).toMonoidHom := by
  have hrep : ∀ a : α, ∃ g : G, g • a = (Quotient.mk'' a : orbitRel.Quotient G α).out := fun a =>
    Quotient.exact' (Quotient.out_eq' (Quotient.mk'' a : orbitRel.Quotient G α))
  choose r hr using hrep
  let F : α → α → Subgroup G := fun a b =>
    (P (Quotient.mk'' a) (r a • b)).comap (MulAut.conj (r a)).toMonoidHom
  have hfwd : ∀ (g : G) a b x, x ∈ F a b → g * x * g⁻¹ ∈ F (g • a) (g • b) := fun g a b x hx => by
    have hi : (Quotient.mk'' (g • a) : orbitRel.Quotient G α) = Quotient.mk'' a :=
      Quotient.sound' ⟨g, rfl⟩
    have hu : r (g • a) * g * (r a)⁻¹ ∈
        stabilizer G (Quotient.mk'' a : orbitRel.Quotient G α).out := by
      rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff.2 (hr a).symm, hr, hi]
    simp only [F, Subgroup.mem_comap, hi]
    simpa [mul_assoc, mul_smul] using hP _ _ hu _ _ hx
  refine ⟨F, fun g a b => SetLike.ext fun x => ⟨fun hx => ?_, fun hx => hfwd g a b x hx⟩,
    fun i b => ?_, fun a b => ⟨r a, _, hr a, rfl⟩⟩
  · simpa [mul_assoc] using hfwd g⁻¹ _ _ _ hx
  · have hi : (Quotient.mk'' i.out : orbitRel.Quotient G α) = i := Quotient.out_eq' i
    have hu : r i.out ∈ stabilizer G i.out := by
      have := hr i.out
      rw [hi] at this
      exact this
    refine SetLike.ext fun x => ?_
    simp only [F, Subgroup.mem_comap, hi]
    refine ⟨fun hx => ?_, fun hx => hP _ _ hu _ _ hx⟩
    simpa [mul_assoc] using hP _ _ (inv_mem hu) _ _ hx

/-- Families at representative nodes give an equivariant family of finite index on all edges. -/
theorem exists_edgeFamily (hadj : ∀ (g : G) a b, T.Adj a b → T.Adj (g • a) (g • b))
    (P : orbitRel.Quotient G α → α → Subgroup G)
    (hP : ∀ i, IsEdgeFamily G T (Quotient.out i) (P i)) :
    ∃ F : α → α → Subgroup G, IsEquivariant G F ∧
      (∀ i b, T.Adj (Quotient.out i) b → F (Quotient.out i) b = P i b) ∧
      ∀ a b, T.Adj a b → (F a b).relIndex (stabilizer G a ⊓ stabilizer G b) ≠ 0 := by
  classical
  let P' : orbitRel.Quotient G α → α → Subgroup G := fun i b =>
    if T.Adj i.out b then P i b else ⊤
  obtain ⟨F, hF, hFP, hFa⟩ := exists_equivariant_extension P' fun i h hh b x hx => by
    by_cases hb : T.Adj i.out b
    · simp only [P', if_pos hb] at hx
      simp only [P']
      rw [if_pos (mem_stabilizer_iff.1 hh ▸ hadj h _ _ hb)]
      exact (hP i).2.2 h hh b hb x hx
    · simp only [P']
      rw [if_neg fun hb' => hb ?_]
      · trivial
      · have := hadj h⁻¹ _ _ hb'
        rwa [inv_smul_smul, inv_smul_eq_iff.2 (mem_stabilizer_iff.1 hh).symm] at this
  refine ⟨F, hF, fun i b hb => (hFP i b).trans (if_pos hb), fun a b hab => ?_⟩
  obtain ⟨g, i, hg, hFab⟩ := hFa a b
  rw [hFab, Subgroup.relIndex_comap, map_conj_inf_stabilizer, hg]
  have hb : T.Adj i.out (g • b) := hg ▸ hadj g a b hab
  simp only [P']
  rw [if_pos hb]
  exact (hP i).2.1 _ hb

/-- Two families of finite index on all edges meet in a symmetric one, an edge family at each
node. -/
theorem isEdgeFamily_symmetrise {F : α → α → Subgroup G} (hF : IsEquivariant G F)
    (hFi : ∀ a b, T.Adj a b → (F a b).relIndex (stabilizer G a ⊓ stabilizer G b) ≠ 0) (a : α) :
    IsEdgeFamily G T a fun b => stabilizer G a ⊓ stabilizer G b ⊓ F a b ⊓ F b a := by
  refine ⟨fun b _ => inf_le_left.trans inf_le_left, fun b hab => ?_, fun h hh b _ x hx => ?_⟩
  · refine Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_inf_ne_zero ?_ (hFi a b hab)) ?_
    · simp
    · simpa [inf_comm] using hFi b a hab.symm
  · have ha : h • a = a := hh
    refine ⟨⟨?_, by simpa [ha] using hF.conj_mem h hx.1.2⟩,
      by simpa [ha] using hF.conj_mem h hx.2⟩
    have : h * x * h⁻¹ ∈ (stabilizer G a ⊓ stabilizer G b).map (MulAut.conj h).toMonoidHom :=
      ⟨x, hx.1.1, rfl⟩
    rwa [map_conj_inf_stabilizer, ha] at this

/-- **Compatible families from exact covers.** -/
theorem exists_compatible_of_exact (hadj : ∀ (g : G) a b, T.Adj a b → T.Adj (g • a) (g • b))
    (ker : α → α → Subgroup G → Subgroup G → Subgroup G)
    (hkerE : ∀ a b Tf E, T.Adj a b → ker a b Tf E ≤ E)
    (hkersymm : ∀ a b Tf E, T.Adj a b → ker a b Tf E = ker b a Tf E)
    (hkerconj : ∀ (g : G) a b Tf E, T.Adj a b → (ker a b Tf E).map (MulAut.conj g).toMonoidHom =
      ker (g • a) (g • b) (Tf.map (MulAut.conj g).toMonoidHom)
        (E.map (MulAut.conj g).toMonoidHom))
    (hexact : ∀ a : α, ∃ T₁ : α → Subgroup G, IsEdgeFamily G T a T₁ ∧
      ∀ Tf : α → Subgroup G, IsEdgeFamily G T a Tf → (∀ b, T.Adj a b → Tf b ≤ T₁ b) →
      ∃ E₁ : α → Subgroup G, IsEdgeFamily G T a E₁ ∧
      ∀ E : α → Subgroup G, IsEdgeFamily G T a E → (∀ b, T.Adj a b → E b ≤ E₁ b) →
      ∃ U : Subgroup G, U ≤ stabilizer G a ∧ U.relIndex (stabilizer G a) ≠ 0 ∧
        (∀ h ∈ stabilizer G a, ∀ x ∈ U, h * x * h⁻¹ ∈ U) ∧
        ∀ b, T.Adj a b → U ⊓ stabilizer G b = ker a b (Tf b) (E b))
    {D : Set (α × Subgroup G)} (hD : D.Finite)
    (hDi : ∀ d ∈ D, d.2.relIndex (stabilizer G d.1) ≠ 0) :
    ∃ M : α → Subgroup G, (∀ a, M a ≤ stabilizer G a) ∧
      (∀ a, (M a).relIndex (stabilizer G a) ≠ 0) ∧
      (∀ (g : G) a, ∀ x ∈ M a, g * x * g⁻¹ ∈ M (g • a)) ∧
      (∀ a b, T.Adj a b → ∀ x ∈ M a, x • b = b → x ∈ M b) ∧ ∀ d ∈ D, M d.1 ≤ d.2 := by
  classical
  -- subgroups of finite index inside the prescribed ones
  have hW : ∀ i : orbitRel.Quotient G α, ∃ W : Subgroup G, W ≤ stabilizer G i.out ∧
      W.relIndex (stabilizer G i.out) ≠ 0 ∧
      (∀ h ∈ stabilizer G i.out, ∀ x ∈ W, h * x * h⁻¹ ∈ W) ∧
      ∀ d ∈ D, ∀ g : G, g • d.1 = i.out → W.comap (MulAut.conj g).toMonoidHom ≤ d.2 := by
    intro i
    let δ := {d : α × Subgroup G | d ∈ D ∧ Quotient.mk'' d.1 = i}
    have : Finite δ := (hD.subset fun _ h => h.1).to_subtype
    have he : ∀ d : δ, ∃ g : G, g • (d.1.1 : α) = i.out := fun d => by
      rw [← d.2.2]
      exact Quotient.exact' (Quotient.out_eq' (Quotient.mk'' d.1.1 : orbitRel.Quotient G α))
    choose e he using he
    let C : Subgroup (stabilizer G i.out) :=
      ⨅ d : δ, ((d.1.2).map (MulAut.conj (e d)).toMonoidHom).subgroupOf (stabilizer G i.out)
    have hC : C.FiniteIndex := Subgroup.finiteIndex_iInf fun d => ⟨by
      change ((d.1.2).map (MulAut.conj (e d)).toMonoidHom).relIndex (stabilizer G i.out) ≠ 0
      rw [← he d, stabilizer_smul_eq_stabilizer_map_conj]
      erw [Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj (e d)).injective]
      exact hDi _ d.2.1⟩
    refine ⟨C.normalCore.map (Subgroup.subtype _), Subgroup.map_subtype_le _, ?_, ?_,
      fun d hd g hg x hx => ?_⟩
    · rw [Subgroup.relIndex, Subgroup.subgroupOf,
        Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)]
      exact Subgroup.FiniteIndex.index_ne_zero
    · rintro h hh _ ⟨x, hx, rfl⟩
      exact ⟨⟨h, hh⟩ * x * ⟨h, hh⟩⁻¹, (Subgroup.normalCore_normal C).conj_mem x hx _, rfl⟩
    · obtain ⟨y, hy, hyx⟩ := hx
      let d' : δ := ⟨d, hd, (Quotient.sound' ⟨g⁻¹, inv_smul_eq_iff.2 hg.symm⟩ :
        (Quotient.mk'' d.1 : orbitRel.Quotient G α) = Quotient.mk'' i.out).trans
          (Quotient.out_eq' i)⟩
      have hu : e d' * g⁻¹ ∈ stabilizer G i.out := by
        rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff.2 hg.symm, he d']
      have hmem := Subgroup.mem_iInf.1 (Subgroup.normalCore_le C
        ((Subgroup.normalCore_normal C).conj_mem y hy ⟨_, hu⟩)) d'
      obtain ⟨z, hz, hze⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 hmem)
      have hyx' : (y : G) = g * x * g⁻¹ := hyx
      have hzx : z = x := by
        simpa [hyx', mul_assoc] using hze
      exact hzx ▸ hz
  choose W₀ hW₀le hW₀i hW₀n hW₀D using hW
  obtain ⟨W, hWe, hWr, hWa⟩ :=
    exists_equivariant_extension (fun i _ => W₀ i) fun i h hh _ x hx => hW₀n i h hh x hx
  have hWi : ∀ a b, T.Adj a b → (W a b).relIndex (stabilizer G a ⊓ stabilizer G b) ≠ 0 :=
    fun a b _ => by
      obtain ⟨g, i, hg, hWab⟩ := hWa a b
      rw [hWab, Subgroup.relIndex_comap, map_conj_inf_stabilizer, hg]
      exact fun h => hW₀i i (Subgroup.relIndex_eq_zero_of_le_right inf_le_left h)
  -- the first parameters
  choose T₁ hT₁ hexT using fun i : orbitRel.Quotient G α => hexact i.out
  obtain ⟨T₀, hT₀, hT₀r, hT₀i⟩ := exists_edgeFamily hadj T₁ hT₁
  let Tf : α → α → Subgroup G := fun a b =>
    stabilizer G a ⊓ stabilizer G b ⊓ T₀ a b ⊓ T₀ b a
  have hTf : ∀ a, IsEdgeFamily G T a (Tf a) := isEdgeFamily_symmetrise hT₀ hT₀i
  -- the second parameters, inside the prescribed subgroups
  choose E₁ hE₁ hexE using fun i : orbitRel.Quotient G α => hexT i (Tf i.out) (hTf _)
    fun b hb => (inf_le_left.trans inf_le_right).trans (hT₀r i b hb).le
  obtain ⟨E₀, hE₀, hE₀r, hE₀i⟩ := exists_edgeFamily hadj E₁ hE₁
  let EW : α → α → Subgroup G := fun a b => E₀ a b ⊓ W a b
  have hEW : IsEquivariant G EW := fun g a b => by
    simp only [EW, Subgroup.comap_inf, hE₀ g a b, hWe g a b]
  have hEWi : ∀ a b, T.Adj a b → (EW a b).relIndex (stabilizer G a ⊓ stabilizer G b) ≠ 0 :=
    fun a b hab => Subgroup.relIndex_inf_ne_zero (hE₀i a b hab) (hWi a b hab)
  let E : α → α → Subgroup G := fun a b =>
    stabilizer G a ⊓ stabilizer G b ⊓ EW a b ⊓ EW b a
  have hE : ∀ a, IsEdgeFamily G T a (E a) := isEdgeFamily_symmetrise hEW hEWi
  choose U hUle hUi hUn hUker using fun i : orbitRel.Quotient G α => hexE i (E i.out) (hE _)
    fun b hb => (inf_le_left.trans (inf_le_right.trans inf_le_left)).trans (hE₀r i b hb).le
  -- the family
  obtain ⟨U', hU', -, hU'a⟩ := exists_equivariant_extension (fun i _ => U i ⊓ W₀ i)
    fun i h hh _ x hx => ⟨hUn i h hh x hx.1, hW₀n i h hh x hx.2⟩
  let M : α → Subgroup G := fun a => U' a a
  have hMrep : ∀ a, ∃ (g : G) (i : orbitRel.Quotient G α), g • a = i.out ∧
      M a = (U i ⊓ W₀ i).comap (MulAut.conj g).toMonoidHom := fun a => hU'a a a
  have hMle : ∀ a, M a ≤ stabilizer G a := fun a x hx => by
    obtain ⟨g, i, hg, hMa⟩ := hMrep a
    rw [hMa] at hx
    have : (g * x * g⁻¹) • g • a = g • a := hg ▸ hUle i hx.1
    simpa [mul_smul] using this
  have hconjT : ∀ (g : G) a b (F : α → α → Subgroup G), IsEquivariant G F →
      (stabilizer G a ⊓ stabilizer G b ⊓ F a b ⊓ F b a).map (MulAut.conj g).toMonoidHom =
        stabilizer G (g • a) ⊓ stabilizer G (g • b) ⊓ F (g • a) (g • b) ⊓
          F (g • b) (g • a) := fun g a b F hF => by
    rw [Subgroup.map_inf _ _ _ (MulAut.conj g).injective,
      Subgroup.map_inf _ _ _ (MulAut.conj g).injective, map_conj_inf_stabilizer, hF.map_conj,
      hF.map_conj]
  -- on an edge the family is the kernel
  have hMedge : ∀ a b, T.Adj a b → M a ⊓ stabilizer G b = ker a b (Tf a b) (E a b) := by
    intro a b hab
    obtain ⟨g, i, hg, hMa⟩ := hMrep a
    have hb : T.Adj i.out (g • b) := hg ▸ hadj g a b hab
    have hEW₀ : E i.out (g • b) ≤ W₀ i :=
      (inf_le_left.trans (inf_le_right.trans inf_le_right)).trans (hWr i _).le
    have hkey : U i ⊓ W₀ i ⊓ stabilizer G (g • b) =
        ker i.out (g • b) (Tf i.out (g • b)) (E i.out (g • b)) := by
      rw [inf_right_comm, hUker i _ hb]
      exact inf_eq_left.2 ((hkerE _ _ _ _ hb).trans hEW₀)
    apply Subgroup.map_injective (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).injective
    rw [hkerconj g a b _ _ hab, hconjT g a b T₀ hT₀, hconjT g a b EW hEW,
      Subgroup.map_inf _ _ _ (MulAut.conj g).injective, hMa,
      Subgroup.map_comap_eq_self_of_surjective (MulAut.conj g).surjective,
      ← stabilizer_smul_eq_stabilizer_map_conj, hkey, hg]
  refine ⟨M, hMle, fun a => ?_, fun g a x hx => hU'.conj_mem g hx,
    fun a b hab x hx hxb => ?_, fun d hd x hx => ?_⟩
  · obtain ⟨g, i, hg, hMa⟩ := hMrep a
    rw [hMa, Subgroup.relIndex_comap, ← stabilizer_smul_eq_stabilizer_map_conj, hg]
    exact Subgroup.relIndex_inf_ne_zero (hUi i) (hW₀i i)
  · have h := (hMedge a b hab).le ⟨hx, hxb⟩
    rw [hkersymm a b _ _ hab,
      show Tf a b = Tf b a by simp only [Tf]; ac_rfl,
      show E a b = E b a by simp only [E]; ac_rfl] at h
    exact ((hMedge b a hab.symm).ge h).1
  · obtain ⟨g, i, hg, hMa⟩ := hMrep d.1
    rw [hMa] at hx
    exact hW₀D i d hd g hg hx.2

end SimpleGraph.IsTree
