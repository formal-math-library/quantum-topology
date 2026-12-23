import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Flat families of finite fibres over a tree

A group acts on a tree and on a set that lies over the vertices. An equivariant choice of
bijections between the fibres over the two ends of each edge has, as the tree is simply
connected, one section through each point of one fibre, so the group permutes finitely many
sections. This turns finite data on the stabilisers into a finite quotient of the group.

## Main results

* `TreeAction.exists_section`: sections through every point.
* `TreeAction.exists_normal_finiteIndex_forall_section`: the finite quotient.
* `TreeAction.exists_fibres`: fibres on which each stabiliser acts through a given finite quotient.
* `TreeAction.exists_equivariant_bijection`: bijections with prescribed values.
-/

open MulAction SimpleGraph

universe u v

namespace TreeAction

section Flat

variable {V F : Type*} {T : SimpleGraph V} (t : V → V → F → F) {π : F → V}

/-- A point carried along a walk by the bijections of the edges. -/
def carry : ∀ {a b : V}, T.Walk a b → F → F
  | _, _, .nil => id
  | _, _, .cons (u := a) (v := c) _ q => carry q ∘ t a c

/-- Carrying along a walk with one more edge. -/
theorem carry_concat {a b c : V} (q : T.Walk a b) (h : T.Adj b c) (x : F) :
    carry t (q.concat h) x = t b c (carry t q x) := by
  induction q generalizing x with
  | nil => rfl
  | cons h' q ih => simp only [Walk.concat_cons, carry, Function.comp_apply, ih]

variable {t} (ht : ∀ a b, T.Adj a b → ∀ x, π x = a → π (t a b x) = b ∧ t b a (t a b x) = x)

include ht

/-- A point carried along a walk lies over its end. -/
theorem map_carry {a b : V} (q : T.Walk a b) {x : F} (hx : π x = a) :
    π (carry t q x) = b := by
  induction q generalizing x with
  | nil => exact hx
  | cons h q ih => exact ih (ht _ _ h x hx).1

/-- On a tree there is a flat section through every point. -/
theorem exists_section (hT : T.IsTree) {r : V} {x : F} (hx : π x = r) :
    ∃ s : V → F, s r = x ∧ (∀ v, π (s v) = v) ∧ ∀ a b, T.Adj a b → t a b (s a) = s b := by
  classical
  choose q hq hqu using fun v => hT.existsUnique_path r v
  refine ⟨fun v => carry t (q v) x, ?_, fun v => map_carry ht (q v) hx, fun a b hab => ?_⟩
  · dsimp only
    rw [show q r = Walk.nil from (hqu r _ Walk.IsPath.nil).symm]
    rfl
  · dsimp only
    by_cases hmem : b ∈ (q a).support
    · have hsplit : q a = (q b).concat hab.symm := by
        refine (hqu a _ ?_).symm
        refine (hq b).concat ?_ hab.symm
        intro ha
        exact hT.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath (hq a) (hq b)
          hab hmem ha
      rw [hsplit, carry_concat]
      exact (ht b a hab.symm _ (map_carry ht (q b) hx)).2
    · rw [show q b = (q a).concat hab from (hqu b _ ((hq a).concat hmem hab)).symm,
        carry_concat]

omit ht in
/-- Two flat sections that agree at one vertex agree everywhere. -/
theorem section_unique (hT : T.Connected) {s s' : V → F}
    (hs : ∀ a b, T.Adj a b → t a b (s a) = s b) (hs' : ∀ a b, T.Adj a b → t a b (s' a) = s' b)
    {r : V} (hr : s r = s' r) (v : V) : s v = s' v := by
  obtain ⟨q⟩ := hT.preconnected r v
  induction q with
  | nil => exact hr
  | cons h q ih => exact ih (by rw [← hs _ _ h, ← hs' _ _ h, hr])

omit ht in
/-- An equivariant flat family with a finite fibre gives a normal subgroup of finite index that
carries every flat section to itself. -/
theorem exists_normal_finiteIndex_forall_section {G : Type*} [Group G] [MulAction G V]
    [MulAction G F] (hT : T.IsTree) (hadj : ∀ (g : G) {a b}, T.Adj a b → T.Adj (g • a) (g • b))
    (hπ : ∀ (g : G) x, π (g • x) = g • π x) (hfin : ∀ v, {x | π x = v}.Finite)
    (heq : ∀ (g : G) a b x, T.Adj a b → π x = a → t (g • a) (g • b) (g • x) = g • t a b x)
    (r : V) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ g ∈ N, ∀ s : V → F, (∀ v, π (s v) = v) →
      (∀ a b, T.Adj a b → t a b (s a) = s b) → g • s r = s (g • r) := by
  let X := {s : V → F // (∀ v, π (s v) = v) ∧ ∀ a b, T.Adj a b → t a b (s a) = s b}
  have hmem : ∀ (g : G) (s : X), (∀ v, π (g • s.1 (g⁻¹ • v)) = v) ∧
      ∀ a b, T.Adj a b → t a b (g • s.1 (g⁻¹ • a)) = g • s.1 (g⁻¹ • b) := by
    refine fun g s => ⟨fun v => by rw [hπ, s.2.1, smul_inv_smul], fun a b hab => ?_⟩
    have := heq g (g⁻¹ • a) (g⁻¹ • b) (s.1 (g⁻¹ • a)) (hadj g⁻¹ hab) (s.2.1 _)
    rwa [smul_inv_smul, smul_inv_smul, s.2.2 _ _ (hadj g⁻¹ hab)] at this
  let : MulAction G X :=
    { smul := fun g s => ⟨fun v => g • s.1 (g⁻¹ • v), hmem g s⟩
      one_smul := fun s => Subtype.ext <| funext fun v => by
        show (1 : G) • s.1 ((1 : G)⁻¹ • v) = s.1 v
        simp
      mul_smul := fun g h s => Subtype.ext <| funext fun v => by
        show (g * h) • s.1 ((g * h)⁻¹ • v) = g • h • s.1 (h⁻¹ • g⁻¹ • v)
        simp [mul_smul] }
  have : Finite {x | π x = r} := (hfin r).to_subtype
  have : Finite X := Finite.of_injective (fun s : X => (⟨s.1 r, s.2.1 r⟩ : {x | π x = r}))
    fun s s' h => Subtype.ext <| funext fun v =>
      section_unique hT.connected s.2.2 s'.2.2 (congrArg Subtype.val h) v
  refine ⟨(MulAction.toPermHom G X).ker, inferInstance, Subgroup.finiteIndex_ker _,
    fun g hg s hs hs' => ?_⟩
  have h : g • (⟨s, hs, hs'⟩ : X) = ⟨s, hs, hs'⟩ :=
    Equiv.Perm.ext_iff.1 (MonoidHom.mem_ker.1 hg) _
  have h' : g • s (g⁻¹ • g • r) = s (g • r) := congrFun (congrArg Subtype.val h) (g • r)
  rwa [inv_smul_smul] at h'

end Flat

variable {G : Type u} {V : Type v} [Group G] [MulAction G V]

/-- Over the vertices lie fibres of one finite size, with invariant labels, in which the
stabiliser of a point is the given subgroup at its vertex. -/
theorem exists_fibres (K : V → Subgroup G) (hK : ∀ v, ∀ g ∈ K v, g • v = v)
    (hconj : ∀ (g : G) v, ∀ x ∈ K v, g * x * g⁻¹ ∈ K (g • v)) {M : ℕ} (hM : M ≠ 0)
    (hindex : ∀ v, ((K v).subgroupOf (stabilizer G v)).index ∣ M)
    (L : Type) [Finite L] :
    ∃ (F : Type (max u v)) (_ : MulAction G F) (π : F → V) (lab : F → L),
      (∀ (g : G) x, π (g • x) = g • π x) ∧ (∀ (g : G) x, lab (g • x) = lab x) ∧
      (∀ v, {x | π x = v}.Finite) ∧ (∀ v w, {x | π x = v}.ncard = {x | π x = w}.ncard) ∧
      (∀ x (g : G), g • x = x ↔ g ∈ K (π x)) ∧ ∀ v l, ∃ x, π x = v ∧ lab x = l := by
  classical
  let rep : orbitRel.Quotient G V → V := fun ω => ω.out
  let idx : orbitRel.Quotient G V → ℕ := fun ω =>
    ((K (rep ω)).subgroupOf (stabilizer G (rep ω))).index
  have hidx : ∀ ω, idx ω * (M / idx ω) = M := fun ω => Nat.mul_div_cancel' (hindex _)
  let F := Σ ω : orbitRel.Quotient G V, (G ⧸ K (rep ω)) × Fin (M / idx ω) × L
  let : MulAction G F :=
    { smul := fun g x => ⟨x.1, g • x.2.1, x.2.2⟩
      one_smul := fun x => by
        show (⟨x.1, (1 : G) • x.2.1, x.2.2⟩ : F) = x
        rw [one_smul]
      mul_smul := fun g h x => by
        show (⟨x.1, (g * h) • x.2.1, x.2.2⟩ : F) = ⟨x.1, g • h • x.2.1, x.2.2⟩
        rw [mul_smul] }
  let proj : ∀ ω, G ⧸ K (rep ω) → V := fun ω q =>
    Quotient.liftOn' q (fun g => g • rep ω) fun a b hab => by
      show a • rep ω = b • rep ω
      have h := hK _ _ (QuotientGroup.leftRel_apply.1 hab)
      rw [mul_smul, inv_smul_eq_iff] at h
      exact h.symm
  have hproj : ∀ ω (g : G) (q : G ⧸ K (rep ω)), proj ω (g • q) = g • proj ω q := by
    intro ω g q
    induction q using QuotientGroup.induction_on with
    | H a => exact mul_smul g a (rep ω)
  let π : F → V := fun x => proj x.1 x.2.1
  let lab : F → L := fun x => x.2.2.2
  have hπ : ∀ (g : G) x, π (g • x) = g • π x := fun g x => hproj x.1 g x.2.1
  -- the fibre over each vertex
  have hclass : ∀ ω q, Quotient.mk'' (proj ω q) = ω := by
    intro ω q
    induction q using QuotientGroup.induction_on with
    | H a => exact (Quotient.sound' (orbitRel_apply.2 (mem_orbit _ a))).trans (Quotient.out_eq' ω)
  have hfib : ∀ v, ∃ ω, {x : F | π x = v} =
      (fun y => (⟨ω, y⟩ : F)) '' ({q | proj ω q = v} ×ˢ Set.univ) ∧
      {q | proj ω q = v}.ncard = idx ω := by
    intro v
    refine ⟨Quotient.mk'' v, ?_, ?_⟩
    · ext ⟨ω, y⟩
      constructor
      · intro h
        obtain rfl : Quotient.mk'' v = ω := (congrArg Quotient.mk'' h).symm.trans (hclass ω y.1)
        exact ⟨y, ⟨h, trivial⟩, rfl⟩
      · rintro ⟨y', ⟨hy', -⟩, he⟩
        rw [← he]
        exact hy'
    · set ω : orbitRel.Quotient G V := Quotient.mk'' v
      obtain ⟨a, ha⟩ : ∃ a : G, a • rep ω = v := by
        obtain ⟨a, ha⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G V) v)
        exact ⟨a⁻¹, inv_smul_eq_iff.2 ha.symm⟩
      have hset : {q | proj ω q = v} =
          (fun q => a • q) '' orbit (stabilizer G (rep ω)) (↑(1 : G) : G ⧸ K (rep ω)) := by
        ext q
        constructor
        · induction q using QuotientGroup.induction_on with
          | H b =>
            intro (hb : b • rep ω = v)
            refine ⟨_, ⟨⟨a⁻¹ * b, ?_⟩, rfl⟩, ?_⟩
            · rw [mem_stabilizer_iff, mul_smul, hb, ← ha, inv_smul_smul]
            · show a • ((a⁻¹ * b) • (↑(1 : G) : G ⧸ K (rep ω))) = _
              rw [← mul_smul, mul_inv_cancel_left, MulAction.Quotient.smul_coe, smul_eq_mul,
                mul_one]
        · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
          show proj ω (a • (s : G) • ((1 : G) : G ⧸ K (rep ω))) = v
          rw [hproj, hproj]
          show a • (s : G) • (1 : G) • rep ω = v
          rw [one_smul, mem_stabilizer_iff.1 s.2, ha]
      have hstab : stabilizer (stabilizer G (rep ω)) (↑(1 : G) : G ⧸ K (rep ω)) =
          (K (rep ω)).subgroupOf (stabilizer G (rep ω)) := by
        ext s
        rw [mem_stabilizer_iff, Subgroup.mem_subgroupOf]
        show (s : G) • (↑(1 : G) : G ⧸ K (rep ω)) = _ ↔ _
        rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one,
          inv_mem_iff]
      rw [hset, Set.ncard_image_of_injective _ (MulAction.injective a), ← index_stabilizer,
        hstab]
  have hidx0 : ∀ ω, idx ω ≠ 0 := fun ω h => hM (by rw [← hidx ω, h, zero_mul])
  have hcard : ∀ v, {x | π x = v}.Finite ∧ {x | π x = v}.ncard = M * Nat.card L := by
    intro v
    obtain ⟨ω, he, hn⟩ := hfib v
    have hfin : {q | proj ω q = v}.Finite := Set.finite_of_ncard_ne_zero (hn ▸ hidx0 ω)
    have hinj : Function.Injective fun y => (⟨ω, y⟩ : F) := fun _ _ h =>
      eq_of_heq (Sigma.mk.inj h).2
    rw [he]
    refine ⟨(hfin.prod Set.finite_univ).image _, ?_⟩
    rw [Set.ncard_image_of_injective _ hinj, Set.ncard_prod, hn, Set.ncard_univ,
      Nat.card_prod, Nat.card_fin, ← mul_assoc, hidx]
  refine ⟨F, inferInstance, π, lab, hπ, fun g x => rfl, fun v => (hcard v).1,
    fun v w => (hcard v).2.trans (hcard w).2.symm, fun ⟨ω, q, j⟩ g => ?_, fun v l => ?_⟩
  · induction q using QuotientGroup.induction_on with
    | H a =>
      show (⟨ω, g • (a : G ⧸ K (rep ω)), j⟩ : F) = ⟨ω, a, j⟩ ↔ g ∈ K (a • rep ω)
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq, and_true,
        MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq]
      constructor
      · intro h
        simpa [mul_assoc] using hconj a _ _ (inv_mem h)
      · intro h
        have := inv_mem (hconj a⁻¹ _ _ h)
        rw [inv_smul_smul] at this
        simpa [mul_assoc] using this
  · obtain ⟨ω, he, hn⟩ := hfib v
    obtain ⟨q, hq⟩ := Set.nonempty_of_ncard_ne_zero (hn ▸ hidx0 ω)
    have hpos : 0 < M / idx ω := Nat.pos_of_ne_zero fun h => hM (by rw [← hidx ω, h, mul_zero])
    exact ⟨⟨ω, q, ⟨0, hpos⟩, l⟩, hq, rfl⟩

/-- Two invariant finite sets of one size, on which a subgroup acts with one and the same
stabiliser at all points, are equivariantly in bijection, with values prescribed at points of
different orbits. -/
theorem exists_equivariant_bijection {F : Type*} [MulAction G F] (E : Subgroup G) (S : Set G)
    {A B : Set F} (hA : A.Finite) (hB : B.Finite) (hcard : A.ncard = B.ncard)
    (hAE : ∀ e ∈ E, ∀ x ∈ A, e • x ∈ A ∧ (e • x = x ↔ e ∈ S))
    (hBE : ∀ e ∈ E, ∀ x ∈ B, e • x ∈ B ∧ (e • x = x ↔ e ∈ S))
    {ι : Type} [Finite ι] (y z : ι → F) (hyA : ∀ i, y i ∈ A) (hzB : ∀ i, z i ∈ B)
    (hy : ∀ i j, ∀ e ∈ E, e • y i = y j → i = j) (hz : ∀ i j, ∀ e ∈ E, e • z i = z j → i = j) :
    ∃ f f' : F → F, (∀ x ∈ A, f x ∈ B ∧ f' (f x) = x) ∧ (∀ x ∈ B, f' x ∈ A ∧ f (f' x) = x) ∧
      (∀ e ∈ E, ∀ x ∈ A, f (e • x) = e • f x) ∧ ∀ i, f (y i) = z i := by
  classical
  induction hn : A.ncard using Nat.strong_induction_on generalizing A B ι with
  | _ n ih =>
  rcases A.eq_empty_or_nonempty with hA0 | ⟨x₀, hx₀⟩
  · subst hA0
    have hB0 : B = ∅ := (Set.ncard_eq_zero hB).1 (by rw [← hcard]; exact Set.ncard_empty F)
    subst hB0
    exact ⟨id, id, by simp, by simp, by simp, fun i => absurd (hyA i) (Set.notMem_empty _)⟩
  -- a first pair of points, prescribed if one is
  obtain ⟨a, ha, b, hb, ι', _, k, hk, hia, hib, hpre⟩ : ∃ a ∈ A, ∃ b ∈ B, ∃ (ι' : Type)
      (_ : Finite ι') (k : ι' → ι), Function.Injective k ∧
      (∀ i, ∀ e ∈ E, e • a ≠ y (k i)) ∧ (∀ i, ∀ e ∈ E, e • b ≠ z (k i)) ∧
      ∀ i, (y i = a ∧ z i = b) ∨ i ∈ Set.range k := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero
        (hcard ▸ (Set.Nonempty.ncard_pos hA ⟨x₀, hx₀⟩).ne')
      exact ⟨x₀, hx₀, b, hb, ι, inferInstance, id, Function.injective_id, isEmptyElim,
        isEmptyElim, isEmptyElim⟩
    · refine ⟨y i₀, hyA i₀, z i₀, hzB i₀, {i // i ≠ i₀}, inferInstance, Subtype.val,
        Subtype.val_injective, fun i e he h => i.2 (hy _ _ e he h).symm,
        fun i e he h => i.2 (hz _ _ e he h).symm, fun i => ?_⟩
      by_cases hi : i = i₀
      · exact Or.inl ⟨hi ▸ rfl, hi ▸ rfl⟩
      · exact Or.inr ⟨⟨i, hi⟩, rfl⟩
  let Oa : Set F := {x | ∃ e ∈ E, e • a = x}
  let Ob : Set F := {x | ∃ e ∈ E, e • b = x}
  have hOa : Oa ⊆ A := fun x ⟨e, he, hx⟩ => hx ▸ (hAE e he a ha).1
  have hOb : Ob ⊆ B := fun x ⟨e, he, hx⟩ => hx ▸ (hBE e he b hb).1
  have hclosed : ∀ {c x : F} {e : G}, e ∈ E → (¬∃ d ∈ E, d • c = x) → ¬∃ d ∈ E, d • c = e • x :=
    fun {c x e} he hx ⟨d, hd, h⟩ => hx ⟨e⁻¹ * d, mul_mem (inv_mem he) hd,
      by rw [mul_smul, h, inv_smul_smul]⟩
  have hsame : ∀ d ∈ E, ∀ e ∈ E, (d • a = e • a ↔ d • b = e • b) := by
    intro d hd e he
    have hde := mul_mem (inv_mem he) hd
    rw [← inv_smul_eq_iff (g := e), ← mul_smul, (hAE _ hde a ha).2, ← (hBE _ hde b hb).2,
      mul_smul, inv_smul_eq_iff]
  -- the bijection on the first orbit
  let g : F → F := fun x => if h : ∃ e ∈ E, e • a = x then h.choose • b else x
  let g' : F → F := fun x => if h : ∃ e ∈ E, e • b = x then h.choose • a else x
  have hg : ∀ e ∈ E, g (e • a) = e • b := fun e he => by
    have h : ∃ d ∈ E, d • a = e • a := ⟨e, he, rfl⟩
    show dite _ _ _ = _
    rw [dif_pos h]
    exact (hsame _ h.choose_spec.1 e he).1 h.choose_spec.2
  have hg' : ∀ e ∈ E, g' (e • b) = e • a := fun e he => by
    have h : ∃ d ∈ E, d • b = e • b := ⟨e, he, rfl⟩
    show dite _ _ _ = _
    rw [dif_pos h]
    exact (hsame _ h.choose_spec.1 e he).2 h.choose_spec.2
  have hncard : (A \ Oa).ncard = (B \ Ob).ncard := by
    have : Oa.ncard = Ob.ncard := by
      refine Set.ncard_congr (fun x _ => g x) ?_ ?_ ?_
      · rintro x ⟨e, he, rfl⟩
        exact ⟨e, he, (hg e he).symm⟩
      · rintro x x' ⟨e, he, rfl⟩ ⟨e', he', rfl⟩ h
        rw [hg e he, hg e' he'] at h
        exact (hsame e he e' he').2 h
      · rintro x ⟨e, he, rfl⟩
        exact ⟨e • a, ⟨e, he, rfl⟩, hg e he⟩
    rw [Set.ncard_sdiff hOa (hA.subset hOa), Set.ncard_sdiff hOb (hB.subset hOb), hcard, this]
  have hlt : (A \ Oa).ncard < n := hn ▸ Set.ncard_lt_ncard
    ⟨Set.sdiff_subset, fun h => (h ha).2 ⟨1, one_mem _, one_smul _ a⟩⟩ hA
  obtain ⟨f, f', hf, hf', heqv, hfy⟩ := ih _ hlt (hA.subset Set.sdiff_subset)
    (hB.subset Set.sdiff_subset) hncard
    (fun e he x hx => ⟨⟨(hAE e he x hx.1).1, hclosed he hx.2⟩, (hAE e he x hx.1).2⟩)
    (fun e he x hx => ⟨⟨(hBE e he x hx.1).1, hclosed he hx.2⟩, (hBE e he x hx.1).2⟩)
    (y ∘ k) (z ∘ k) (fun i => ⟨hyA _, fun ⟨e, he, h⟩ => hia i e he h⟩)
    (fun i => ⟨hzB _, fun ⟨e, he, h⟩ => hib i e he h⟩)
    (fun i j e he h => hk (hy _ _ e he h)) (fun i j e he h => hk (hz _ _ e he h)) rfl
  refine ⟨fun x => if x ∈ Oa then g x else f x, fun x => if x ∈ Ob then g' x else f' x,
    fun x hx => ?_, fun x hx => ?_, fun e he x hx => ?_, fun i => ?_⟩
  · by_cases h : x ∈ Oa
    · obtain ⟨e, he, rfl⟩ := h
      have h' : e • b ∈ Ob := ⟨e, he, rfl⟩
      simp only [if_pos (show e • a ∈ Oa from ⟨e, he, rfl⟩), hg e he, if_pos h', hg' e he]
      exact ⟨hOb h', trivial⟩
    · obtain ⟨h₁, h₂⟩ := hf x ⟨hx, h⟩
      simp only [if_neg h, if_neg h₁.2, h₂]
      exact ⟨h₁.1, trivial⟩
  · by_cases h : x ∈ Ob
    · obtain ⟨e, he, rfl⟩ := h
      have h' : e • a ∈ Oa := ⟨e, he, rfl⟩
      simp only [if_pos (show e • b ∈ Ob from ⟨e, he, rfl⟩), hg' e he, if_pos h', hg e he]
      exact ⟨hOa h', trivial⟩
    · obtain ⟨h₁, h₂⟩ := hf' x ⟨hx, h⟩
      simp only [if_neg h, if_neg h₁.2, h₂]
      exact ⟨h₁.1, trivial⟩
  · by_cases h : x ∈ Oa
    · obtain ⟨d, hd, rfl⟩ := h
      simp only [if_pos (show d • a ∈ Oa from ⟨d, hd, rfl⟩),
        if_pos (show e • d • a ∈ Oa from ⟨e * d, mul_mem he hd, mul_smul e d a⟩)]
      rw [hg d hd, ← mul_smul, hg _ (mul_mem he hd), mul_smul]
    · simp only [if_neg h, if_neg (show e • x ∉ Oa from hclosed he h)]
      exact heqv e he x ⟨hx, h⟩
  · rcases hpre i with ⟨h₁, h₂⟩ | ⟨i', rfl⟩
    · simpa [h₁, h₂, show a ∈ Oa from ⟨1, one_mem _, one_smul _ a⟩] using hg 1 (one_mem _)
    · have hnot : y (k i') ∉ Oa := fun ⟨e, he, h⟩ => hia i' e he h
      simp only [if_neg hnot]
      exact hfy i'

end TreeAction
