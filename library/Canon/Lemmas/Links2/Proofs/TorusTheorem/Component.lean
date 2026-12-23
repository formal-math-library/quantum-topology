/-
The crossing components of the translates of a set in the proof of the torus theorem.
-/
import Canon.Lemmas.Links2.AlmostInvariant.Crossing
import Canon.Lemmas.Links2.Proofs.TorusTheorem.Cut
import Canon.Lemmas.TorusTheorem.Component
import Canon.Published2.NestedSets.Basic
import Canon.Published2.NestedSets.CrossComponent

/-!
# Crossing components in the proof of the torus theorem

The proof of the torus theorem joins the translates of a set and their complements when each side of
one meets each side of the other. Officially two almost invariant sets cross when they do so in
large sets; a small corner does not count. On the planes over the boundary of a 3-manifold, for
which the proof uses it, there is no difference: a corner of two crossing planes that is not empty
is not small.

The official component of a plane contains with each set also its complement. So it is the component
of the proof if the plane crosses another one. Otherwise the component of the proof has one member,
and the official one also contains its complement.

For other actions the two notions of crossing differ, for instance on the integers.

## Main results

* `Published2.Links.TorusTheorem.crosses_iff_of_isPlane`: two planes cross in the sense of the proof
  exactly if they cross as almost invariant sets.
* `Published2.Links.TorusTheorem.crossComponent_eq`: the official component, from that of the proof.
* `Published2.Links.TorusTheorem.component_eq`: the component of the proof, from the official one.
* `Published2.Links.TorusTheorem.component_ne`: on the integers the components differ.
-/

open Relation Set
open scoped Pointwise

namespace Published2.Links.TorusTheorem

open _root_.TorusTheorem (IsPlane IsPlaneSystem component sides)
open NestedSets (crossComponent translates)

variable {G W : Type*} [Group G] [MulAction G W] {A B : Subgroup G} {Z D P : Set W}

/-- If a plane crosses a set, then the stabiliser of a point does not lie in finitely many cosets of
the group of the plane. -/
theorem not_isHFinite_stabilizer (hS : IsPlaneSystem G W) (h : IsPlane A Z)
    (hX : _root_.TorusTheorem.Crosses Z D) (w : W) :
    ¬ RelativeEnds.IsHFinite A (MulAction.stabilizer G w : Set G) := by
  rintro ⟨F, hF, hw⟩
  obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, ⟨c, hc, hc'⟩, h₄⟩ := hX
  obtain ⟨d, hd⟩ := (ne_univ_iff_exists_notMem _).1 h₄
  have hi : (MulAction.stabilizer G w ⊓ A).relIndex (MulAction.stabilizer G w) ≠ 0 := by
    rw [Subgroup.inf_relIndex_left]
    refine _root_.TorusTheorem.relIndex_ne_zero_of_cover hF fun g hg => ?_
    obtain ⟨k, hk, f, hf, rfl⟩ := hw hg
    exact ⟨f, hf, by simpa using hk⟩
  have hw : IsPlane (MulAction.stabilizer G w) ({w} : Set W) := by
    obtain ⟨e⟩ := hS.stabilizer_equiv w
    refine ⟨_root_.TorusTheorem.nonempty_frame e, _root_.TorusTheorem.isCut_singleton w,
      singleton_nonempty w, fun e => hb' ?_⟩
    rw [show b = w from e.ge (mem_univ b), ← show a = w from e.ge (mem_univ a)]
    exact ha'
  rcases hw.eq_or_eq_compl hS h hi with rfl | rfl
  · rw [show b = w from hb, ← show a = w from ha] at hb'
    exact hb' ha'
  · rw [mem_union, not_or, notMem_compl_iff] at hd
    rw [notMem_compl_iff] at hc'
    rw [show d = w from hd.1, ← show c = w from hc'] at hd
    exact hd.2 hc

/-- A plane that crosses a set is a nontrivial almost invariant set. -/
theorem isNontrivial_of_crosses (hS : IsPlaneSystem G W) (h : IsPlane A Z)
    (hX : _root_.TorusTheorem.Crosses Z D) : AlmostInvariant.IsNontrivial A Z := by
  have hZ := (isCut_iff A Z).1 h.isCut
  obtain ⟨v, hv⟩ := h.nonempty
  obtain ⟨w, hw⟩ := (ne_univ_iff_exists_notMem Z).1 h.ne_univ
  refine ⟨hZ, v, fun e => not_isHFinite_stabilizer hS h hX v (e.mono fun g hg => ?_), fun e =>
    not_isHFinite_stabilizer hS h hX w ((e.union (hZ.isHFinite v w)).mono fun g hg => ?_)⟩
  · rw [mem_ofPred, show g • v = v from hg]
    exact hv
  · have e : g • w = w := hg
    by_cases hv : g • v ∈ Z
    exacts [.inr ⟨hv, by rwa [e]⟩, .inl hv]

/-- Sets that cross as almost invariant sets cross in the sense of the proof. -/
theorem crosses_of_crosses (h : AlmostInvariant.Crosses A B Z D) :
    _root_.TorusTheorem.Crosses Z D := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.wallsCross
  exact ⟨h₁, h₂, h₃.mono fun _ hx => ⟨hx.2, hx.1⟩, nonempty_compl.1 (compl_union Z D ▸ h₄)⟩

/-- **Crossing planes.** For two planes over the boundary of a 3-manifold: each side of one meets
each side of the other exactly if they cross as almost invariant sets, where small corners do not
count. -/
theorem crosses_iff_of_isPlane (hS : IsPlaneSystem G W) (h : IsPlane A Z) (h' : IsPlane B D) :
    _root_.TorusTheorem.Crosses Z D ↔ AlmostInvariant.Crosses A B Z D := by
  constructor
  · intro hX
    have hZ := isNontrivial_of_crosses hS h hX
    have hD := isNontrivial_of_crosses hS h' hX.symm
    obtain ⟨x, -⟩ := hX.1
    have key {S T : Set W} (hS' : AlmostInvariant.IsNontrivial A S)
        (hT : AlmostInvariant.IsNontrivial B T) (hST : (S ∩ T).Nonempty) :
        ¬ RelativeEnds.IsHFinite A {g : G | g • x ∈ S ∩ T} := by
      obtain ⟨w, hw⟩ := hST
      rw [AlmostInvariant.isHFinite_inter_iff hS' hT x w,
        ← AlmostInvariant.isHFinite_inter_iff hS' hT w w]
      refine fun e => not_isHFinite_stabilizer hS h hX w (e.mono fun g hg => ?_)
      rw [mem_ofPred, show g • w = w from hg]
      exact hw
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hX.nonempty_inter
    refine (AlmostInvariant.crosses_iff hZ hD x).2 ⟨key hZ hD h₁, ?_, ?_, ?_⟩
    · rw [Set.sdiff_eq]
      exact key hZ hD.compl h₂
    · rw [Set.sdiff_eq, inter_comm]
      exact key hZ.compl hD h₃
    · rw [compl_union]
      exact key hZ.compl hD.compl h₄
  · exact crosses_of_crosses

/-- If a set is in the component of `P` in the sense of the proof, then its complement is in that of
the complement of `P`. -/
theorem compl_mem_component_compl {Q : Set W} (h : Q ∈ component G Z P) :
    Qᶜ ∈ component G Z Pᶜ := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    exact ih.tail ⟨_root_.TorusTheorem.compl_mem_sides h.1, h.2.compl_right.symm.compl_right.symm⟩

/-- Two translates of a plane cross in the sense of the proof exactly if they cross as almost
invariant sets over their stabilisers. -/
theorem crosses_iff_stabilizer (hS : IsPlaneSystem G W) (h : IsPlane A Z) {S T : Set W}
    (hS' : S ∈ translates G Z) (hT : T ∈ translates G Z) :
    _root_.TorusTheorem.Crosses S T ↔
      AlmostInvariant.Crosses (MulAction.stabilizer G S) (MulAction.stabilizer G T) S T := by
  obtain ⟨B, hB⟩ := _root_.TorusTheorem.exists_isPlane h hS'
  obtain ⟨C, hC⟩ := _root_.TorusTheorem.exists_isPlane h hT
  refine ⟨fun hX => ?_, fun hX => crosses_of_crosses hX⟩
  have hX' := (crosses_iff_of_isPlane hS hB hC).1 hX
  exact (AlmostInvariant.crosses_stabilizer_iff hX'.1 hX'.2.1).2 hX'

/-- **Components, from those of the proof.** The official component of a translate `P` of a plane
consists of the components of `P` and of its complement in the sense of the proof. -/
theorem crossComponent_eq (hS : IsPlaneSystem G W) (h : IsPlane A Z) (P : translates G Z) :
    (Subtype.val '' crossComponent G (translates G Z) P : Set (Set W)) =
      component G Z P ∪ component G Z (P : Set W)ᶜ := by
  have key (S T : translates G Z) (hST : T ∈ crossComponent G (translates G Z) S) :
      (T : Set W) ∈ component G Z S ∨ (T : Set W) ∈ component G Z (S : Set W)ᶜ := by
    induction hST with
    | rel S T hST =>
      rcases hST with e | hX
      · exact Or.inr (e ▸ .refl)
      · exact Or.inl (.single ⟨T.2, (crosses_iff_stabilizer hS h S.2 T.2).2 hX⟩)
    | refl S => exact Or.inl .refl
    | symm S T _ ih =>
      rcases ih with h' | h'
      · exact Or.inl (_root_.TorusTheorem.component_eq S.2 h' ▸ .refl)
      · refine Or.inr ?_
        have h'' := compl_mem_component_compl h'
        rw [compl_compl] at h''
        rw [_root_.TorusTheorem.component_eq S.2 h'']
        exact .refl
    | trans S T U _ _ ih ih' =>
      rcases ih with h₁ | h₁ <;> rcases ih' with h₂ | h₂
      · exact Or.inl (h₁.trans h₂)
      · exact Or.inr ((compl_mem_component_compl h₁).trans h₂)
      · exact Or.inr (h₁.trans h₂)
      · have h₃ := compl_mem_component_compl h₁
        rw [compl_compl] at h₃
        exact Or.inl (h₃.trans h₂)
  have sub (S : translates G Z) {T : Set W} (hT : T ∈ component G Z S) :
      ∃ T' ∈ crossComponent G (translates G Z) S, (T' : Set W) = T := by
    induction hT with
    | refl => exact ⟨S, EqvGen.refl S, rfl⟩
    | @tail _ T _ h' ih =>
      obtain ⟨T', hT', rfl⟩ := ih
      exact ⟨⟨T, h'.1⟩, EqvGen.trans _ _ _ hT' (EqvGen.rel _ _
        (Or.inr ((crosses_iff_stabilizer hS h T'.2 h'.1).1 h'.2))), rfl⟩
  ext Q
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact key P Q hQ
  · rintro (hQ | hQ)
    · exact sub P hQ
    · obtain ⟨Q', hQ', e⟩ := sub ⟨_, _root_.TorusTheorem.compl_mem_sides P.2⟩ hQ
      exact ⟨Q', EqvGen.trans _ _ _ (EqvGen.rel _ _ (Or.inl rfl)) hQ', e⟩

/-- **Components of the proof, from the official ones.** The component of a translate `P` of a plane
in the sense of the proof is the official component if `P` crosses another translate, and otherwise
it has the one member `P`. -/
theorem component_eq (hS : IsPlaneSystem G W) (h : IsPlane A Z) (P : translates G Z) :
    component G Z P = {Q : Set W | Q ∈ Subtype.val '' crossComponent G (translates G Z) P ∧
      (Q = P ∨ ∃ R ∈ translates G Z, AlmostInvariant.Crosses (MulAction.stabilizer G (P : Set W))
        (MulAction.stabilizer G R) (P : Set W) R)} := by
  rw [crossComponent_eq hS h P]
  ext Q
  constructor
  · intro hQ
    refine ⟨Or.inl hQ, ?_⟩
    rcases hQ.cases_head with e | ⟨R, hR, -⟩
    exacts [Or.inl e.symm, Or.inr ⟨R, hR.1, (crosses_iff_stabilizer hS h P.2 hR.1).1 hR.2⟩]
  · rintro ⟨hQ, rfl | ⟨R, hR, hX⟩⟩
    · exact .refl
    · have hP' := _root_.TorusTheorem.compl_mem_component P.2
        ⟨R, hR, (crosses_iff_stabilizer hS h P.2 hR).2 hX⟩ .refl
      rwa [_root_.TorusTheorem.component_eq P.2 hP', union_self] at hQ

/-- **For other actions the components differ.** On the integers the set `{-2, 0, 1, 2, …}` crosses
its translate by one in the sense of the proof, but only in small corners. So the translate is in
the component of the proof and not in the official one. -/
theorem component_ne {Z : Set ℤ} (hZ : Z = insert (-2) (Ici 0))
    (P : translates (Multiplicative ℤ) Z) (hP : (P : Set ℤ) = Z) :
    Multiplicative.ofAdd (1 : ℤ) • Z ∈ component (Multiplicative ℤ) Z P ∧
      Multiplicative.ofAdd (1 : ℤ) • Z ∉
        Subtype.val '' crossComponent (Multiplicative ℤ) (translates (Multiplicative ℤ) Z) P := by
  have mem (g : Multiplicative ℤ) (n : ℤ) : n ∈ g • Z ↔ n - g.toAdd = -2 ∨ 0 ≤ n - g.toAdd := by
    rw [mem_smul_set_iff_inv_smul_mem, hZ, show g⁻¹ • n = n - g.toAdd from
      (neg_add_eq_sub g.toAdd n)]
    rfl
  have no (H K : Subgroup (Multiplicative ℤ)) (g k : Multiplicative ℤ) :
      ¬ AlmostInvariant.Crosses H K (g • Z) (k • Z) :=
    AlmostInvariant.not_crosses_of_subset H K (a := min g.toAdd k.toAdd - 2)
      (b := max g.toAdd k.toAdd)
      (fun n hn => (mem g n).2 (by rw [mem_Ici] at hn; omega))
      (fun n hn => by rw [mem g n] at hn; rw [mem_Ici]; omega)
      (fun n hn => (mem k n).2 (by rw [mem_Ici] at hn; omega))
      (fun n hn => by rw [mem k n] at hn; rw [mem_Ici]; omega)
  have no' (H K : Subgroup (Multiplicative ℤ)) {S T : Set ℤ}
      (hS : S ∈ translates (Multiplicative ℤ) Z) (hT : T ∈ translates (Multiplicative ℤ) Z) :
      ¬ AlmostInvariant.Crosses H K S T := by
    obtain ⟨g, rfl | rfl⟩ := hS <;> obtain ⟨k, rfl | rfl⟩ := hT <;> intro h
    · exact no H K g k h
    · exact no H K g k (by simpa using h.compl_right)
    · exact no H K g k (by simpa using h.compl_left)
    · exact no H K g k (by simpa using h.compl_right.compl_left)
  have h₀ (n : ℤ) : n ∈ Z ↔ n = -2 ∨ 0 ≤ n := by rw [hZ]; rfl
  have h₁ (n : ℤ) : n ∈ Multiplicative.ofAdd (1 : ℤ) • Z ↔ n - 1 = -2 ∨ 0 ≤ n - 1 := mem _ n
  have hX : _root_.TorusTheorem.Crosses Z (Multiplicative.ofAdd (1 : ℤ) • Z) :=
    ⟨⟨1, (h₀ 1).2 (by simp), (h₁ 1).2 (by simp)⟩,
      ⟨0, (h₀ 0).2 (by simp), fun h => by simpa using (h₁ 0).1 h⟩,
      ⟨-1, (h₁ (-1)).2 (by simp), fun h => by simpa using (h₀ (-1)).1 h⟩,
      (ne_univ_iff_exists_notMem _).2 ⟨-3, fun h => h.elim (fun h => by simpa using (h₀ (-3)).1 h)
        fun h => by simpa using (h₁ (-3)).1 h⟩⟩
  constructor
  · rw [hP]
    exact .single ⟨⟨_, Or.inl rfl⟩, hX⟩
  · have key (S T : translates (Multiplicative ℤ) Z)
        (h : T ∈ crossComponent (Multiplicative ℤ) (translates (Multiplicative ℤ) Z) S) :
        (T : Set ℤ) = S ∨ (T : Set ℤ) = (S : Set ℤ)ᶜ := by
      induction h with
      | rel S T h => exact Or.inr (h.resolve_right (no' _ _ S.2 T.2))
      | refl S => exact Or.inl rfl
      | symm S T _ ih => exact ih.imp Eq.symm fun e => by rw [e, compl_compl]
      | trans S T U _ _ ih ih' =>
        rcases ih with e | e <;> rcases ih' with e' | e' <;> simp [e, e']
    rintro ⟨Q, hQ, hQ'⟩
    rcases key P Q hQ with e | e <;> rw [hP, hQ'] at e
    · simpa using (h₁ 0).1 ((Set.ext_iff.1 e 0).2 ((h₀ 0).2 (by simp)))
    · exact (Set.ext_iff.1 e 1).1 ((h₁ 1).2 (by simp)) ((h₀ 1).2 (by simp))

end Published2.Links.TorusTheorem
