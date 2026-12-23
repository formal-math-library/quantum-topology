import Canon.Lemmas.GroupTheory.TreeAction.FlatFibres
import Mathlib.Logic.Basic
import Mathlib.SetTheory.Cardinal.Order

/-!
# Finite quotients of groups acting on trees

Let a group act on a tree without inversions, and let each vertex stabiliser carry a normal
subgroup of bounded finite index, equivariantly and so that the two subgroups at the ends of an
edge meet the edge stabiliser in the same subgroup. Then an element survives in some finite
quotient when the path from a vertex to its translate does not backtrack modulo these subgroups.
This is the gluing step in Hempel's proof that 3-manifold groups are residually finite.

## Main result

* `TreeAction.exists_normal_finiteIndex_notMem`
-/

open MulAction SimpleGraph

namespace TreeAction

variable {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V} {K : V → Subgroup G}
  {F : Type*} [MulAction G F] {π : F → V}

/-- The choice of one orientation in each orbit of edges. -/
theorem exists_orientation (hinv : ∀ (g : G) a b, T.Adj a b → g • a = b → g • b ≠ a) :
    ∃ pos : V → V → Prop, (∀ (g : G) a b, pos (g • a) (g • b) ↔ pos a b) ∧
      ∀ a b, T.Adj a b → (pos a b ↔ ¬pos b a) := by
  classical
  let cl : V → V → orbitRel.Quotient G (V × V) := fun a b => Quotient.mk'' (a, b)
  refine ⟨fun a b => WellOrderingRel (cl a b) (cl b a), fun g a b => ?_, fun a b hab => ?_⟩
  · have h : ∀ a b, cl (g • a) (g • b) = cl a b := fun a b =>
      Quotient.sound' (orbitRel_apply.2 (mem_orbit (a, b) g))
    simp only [h]
  · have hne : cl a b ≠ cl b a := by
      intro h
      obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.exact' h.symm)
      simp only [Prod.smul_mk, Prod.mk.injEq] at hg
      exact hinv g a b hab hg.1 hg.2
    rcases trichotomous_of WellOrderingRel (cl a b) (cl b a) with h | h | h
    · exact iff_of_true h (asymm h)
    · exact absurd h hne
    · exact iff_of_false (asymm h) (not_not.2 h)

/-- Equivariant bijections between neighbouring fibres that carry the given points along a path
without backtracking. -/
theorem exists_flat_family
    (hadj : ∀ (g : G) {a b}, T.Adj a b → T.Adj (g • a) (g • b))
    (hinv : ∀ (g : G) a b, T.Adj a b → g • a = b → g • b ≠ a)
    (hedge : ∀ a b, T.Adj a b → ∀ x ∈ K a, x • b = b → x ∈ K b)
    (hπ : ∀ (g : G) x, π (g • x) = g • π x) (hfin : ∀ v, {x | π x = v}.Finite)
    (hcard : ∀ v w, {x | π x = v}.ncard = {x | π x = w}.ncard)
    (hstab : ∀ x (g : G), g • x = x ↔ g ∈ K (π x))
    {r w : V} (p : T.Walk r w)
    (hturn : ∀ i, i + 2 ≤ p.length → ∀ k ∈ K (p.getVert (i + 1)),
      k • p.getVert i ≠ p.getVert (i + 2))
    (x : ℕ → F) (hx : ∀ i ≤ p.length, π (x i) = p.getVert i) {L : Type*} (lab : F → L)
    (hlab : ∀ (g : G) y, lab (g • y) = lab y)
    (hlabx : ∀ i ≤ p.length, ∀ j ≤ p.length, lab (x i) = lab (x j) → i = j) :
    ∃ t : V → V → F → F,
      (∀ a b, T.Adj a b → ∀ y, π y = a → π (t a b y) = b ∧ t b a (t a b y) = y) ∧
      (∀ (g : G) a b y, T.Adj a b → π y = a → t (g • a) (g • b) (g • y) = g • t a b y) ∧
      ∀ i < p.length, t (p.getVert i) (p.getVert (i + 1)) (x i) = x (i + 1) := by
  classical
  obtain ⟨pos, hpos, hpos'⟩ := exists_orientation (T := T) hinv
  let cl : V → V → orbitRel.Quotient G (V × V) := fun a b => Quotient.mk'' (a, b)
  have hcl : ∀ (g : G) a b, cl (g • a) (g • b) = cl a b := fun g a b =>
    Quotient.sound' (orbitRel_apply.2 (mem_orbit (a, b) g))
  -- the translation carrying the chosen edge of an orbit to a given one
  have hex : ∀ a b, ∃ h : G, h • (cl a b).out.1 = a ∧ h • (cl a b).out.2 = b := fun a b => by
    obtain ⟨h, hh⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G (V × V)) (a, b))
    simp only [Prod.smul_def, Prod.ext_iff] at hh
    exact ⟨h⁻¹, inv_smul_eq_iff.2 hh.1.symm, inv_smul_eq_iff.2 hh.2.symm⟩
  choose h ha hb using hex
  -- the ends of the edges of the path in the chosen orientation
  let σ : ℕ → ℕ := fun j => if pos (p.getVert j) (p.getVert (j + 1)) then j else j + 1
  let τ : ℕ → ℕ := fun j => if pos (p.getVert j) (p.getVert (j + 1)) then j + 1 else j
  have hστ : ∀ j < p.length, (σ j = j ∧ τ j = j + 1 ∨ σ j = j + 1 ∧ τ j = j) ∧
      pos (p.getVert (σ j)) (p.getVert (τ j)) := fun j hj => by
    by_cases hp : pos (p.getVert j) (p.getVert (j + 1))
    · simp [σ, τ, hp]
    · simp only [σ, τ, if_neg hp, or_true, and_self, true_and]
      by_contra hn
      exact hp ((hpos' _ _ (p.adj_getVert_succ hj)).2 hn)
  -- two edges of the path with one first end differ modulo the stabiliser of that point
  have huniq : ∀ σ' τ' : ℕ → ℕ,
      (∀ j < p.length, σ' j = j ∧ τ' j = j + 1 ∨ σ' j = j + 1 ∧ τ' j = j) →
      ∀ j < p.length, ∀ l < p.length, ∀ k : G, k • x (σ' j) = x (σ' l) →
        k • p.getVert (τ' j) = p.getVert (τ' l) → j = l := by
    intro σ' τ' hst j hj l hl k hk hk'
    have hle : ∀ m < p.length, σ' m ≤ p.length := fun m hm => by
      rcases hst m hm with h | h <;> omega
    have hsame : σ' j = σ' l := hlabx _ (hle j hj) _ (hle l hl) (by rw [← hk, hlab])
    by_contra hne
    rw [← hsame] at hk
    have hmem : k ∈ K (p.getVert (σ' j)) := by
      rw [← hx _ (hle j hj)]; exact (hstab _ k).1 hk
    rcases hst j hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hst l hl with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · omega
    · obtain rfl : j = l + 1 := by omega
      rw [h₂, h₄] at hk'
      rw [h₁] at hmem
      exact hturn l (by omega) k⁻¹ (inv_mem hmem) (inv_smul_eq_iff.2 hk'.symm)
    · obtain rfl : l = j + 1 := by omega
      rw [h₂, h₄] at hk'
      rw [h₁] at hmem
      exact hturn j (by omega) k hmem hk'
    · omega
  -- a bijection for each orbit of edges
  have hω : ∀ ω : orbitRel.Quotient G (V × V), T.Adj ω.out.1 ω.out.2 →
      ∃ f f' : F → F, (∀ y, π y = ω.out.1 → π (f y) = ω.out.2 ∧ f' (f y) = y) ∧
        (∀ y, π y = ω.out.2 → π (f' y) = ω.out.1 ∧ f (f' y) = y) ∧
        (∀ e : G, e • ω.out.1 = ω.out.1 → e • ω.out.2 = ω.out.2 → ∀ y, π y = ω.out.1 →
          f (e • y) = e • f y) ∧
        ∀ j < p.length, cl (p.getVert (σ j)) (p.getVert (τ j)) = ω →
          f ((h (p.getVert (σ j)) (p.getVert (τ j)))⁻¹ • x (σ j)) =
            (h (p.getVert (σ j)) (p.getVert (τ j)))⁻¹ • x (τ j) := by
    intro ω hadjω
    let E : Subgroup G := stabilizer G ω.out.1 ⊓ stabilizer G ω.out.2
    let ι := {j : Fin p.length // cl (p.getVert (σ j)) (p.getVert (τ j)) = ω}
    let k : ι → G := fun i => h (p.getVert (σ i.1)) (p.getVert (τ i.1))
    have hk : ∀ i : ι, k i • ω.out.1 = p.getVert (σ i.1) ∧ k i • ω.out.2 = p.getVert (τ i.1) :=
      fun i => by
        have h₁ := ha (p.getVert (σ i.1)) (p.getVert (τ i.1))
        have h₂ := hb (p.getVert (σ i.1)) (p.getVert (τ i.1))
        rw [i.2] at h₁ h₂
        exact ⟨h₁, h₂⟩
    have hle : ∀ j : Fin p.length, σ j ≤ p.length ∧ τ j ≤ p.length := fun j => by
      rcases (hστ j j.2).1 with h | h <;> omega
    have hfix : ∀ e ∈ E, e • ω.out.1 = ω.out.1 ∧ e • ω.out.2 = ω.out.2 := fun e he => he
    obtain ⟨f, f', hf, hf', heq, hpre⟩ := exists_equivariant_bijection E (S := ↑(K ω.out.1))
      (A := {y | π y = ω.out.1}) (B := {y | π y = ω.out.2}) (hfin _) (hfin _) (hcard _ _)
      (fun e he y (hy : π y = ω.out.1) => ⟨by show π (e • y) = _; rw [hπ, hy, (hfix e he).1],
        by rw [hstab, hy]; rfl⟩)
      (fun e he y (hy : π y = ω.out.2) => ⟨by show π (e • y) = _; rw [hπ, hy, (hfix e he).2],
        by
          rw [hstab, hy]
          exact ⟨fun h' => hedge _ _ hadjω.symm e h' (hfix e he).1,
            fun h' => hedge _ _ hadjω e h' (hfix e he).2⟩⟩)
      (fun i : ι => (k i)⁻¹ • x (σ i.1)) (fun i : ι => (k i)⁻¹ • x (τ i.1))
      (fun i => by show π _ = _; rw [hπ, hx _ (hle i.1).1, ← (hk i).1, inv_smul_smul])
      (fun i => by show π _ = _; rw [hπ, hx _ (hle i.1).2, ← (hk i).2, inv_smul_smul])
      (fun i j e he h' => Subtype.ext (Fin.ext (huniq σ τ (fun m hm => (hστ m hm).1) _ i.1.2 _
        j.1.2 (k j * e * (k i)⁻¹) (by rw [mul_smul, mul_smul, h', smul_inv_smul])
        (by rw [← (hk i).2, mul_smul, mul_smul, inv_smul_smul, (hfix e he).2, (hk j).2]))))
      (fun i j e he h' => Subtype.ext (Fin.ext (huniq τ σ
        (fun m hm => (hστ m hm).1.symm.imp (fun h => ⟨h.2, h.1⟩) fun h => ⟨h.2, h.1⟩) _ i.1.2 _
        j.1.2 (k j * e * (k i)⁻¹) (by rw [mul_smul, mul_smul, h', smul_inv_smul])
        (by rw [← (hk i).1, mul_smul, mul_smul, inv_smul_smul, (hfix e he).1, (hk j).1]))))
    exact ⟨f, f', hf, hf', fun e h₁ h₂ => heq e ⟨h₁, h₂⟩,
      fun j hj hjω => hpre ⟨⟨j, hj⟩, hjω⟩⟩
  have : Nonempty F := ⟨x 0⟩
  choose! f f' hf hf' heq hpre using hω
  have hout : ∀ {a b : V}, T.Adj a b → T.Adj (cl a b).out.1 (cl a b).out.2 := fun {a b} hab => by
    have := hadj (h a b)⁻¹ hab
    rwa [inv_smul_eq_iff.2 (ha a b).symm, inv_smul_eq_iff.2 (hb a b).symm] at this
  have hin : ∀ {a b : V} {y : F}, π y = a → π ((h a b)⁻¹ • y) = (cl a b).out.1 := fun hy => by
    rw [hπ, hy, inv_smul_eq_iff, ha]
  have hin' : ∀ {a b : V} {y : F}, π y = b → π ((h a b)⁻¹ • y) = (cl a b).out.2 := fun hy => by
    rw [hπ, hy, inv_smul_eq_iff, hb]
  -- the bijection of an edge in the chosen orientation, and its inverse
  let tpos : V → V → F → F := fun a b y => h a b • f (cl a b) ((h a b)⁻¹ • y)
  let tneg : V → V → F → F := fun a b y => h a b • f' (cl a b) ((h a b)⁻¹ • y)
  have hmap : ∀ a b, T.Adj a b → ∀ y, π y = a →
      π (tpos a b y) = b ∧ tneg a b (tpos a b y) = y := fun a b hab y hy => by
    obtain ⟨h₁, h₂⟩ := hf _ (hout hab) _ (hin hy)
    refine ⟨by rw [hπ, h₁, hb], ?_⟩
    show h a b • f' _ ((h a b)⁻¹ • h a b • _) = y
    rw [inv_smul_smul, h₂, smul_inv_smul]
  have hmap' : ∀ a b, T.Adj a b → ∀ y, π y = b →
      π (tneg a b y) = a ∧ tpos a b (tneg a b y) = y := fun a b hab y hy => by
    obtain ⟨h₁, h₂⟩ := hf' _ (hout hab) _ (hin' hy)
    refine ⟨by rw [hπ, h₁, ha], ?_⟩
    show h a b • f _ ((h a b)⁻¹ • h a b • _) = y
    rw [inv_smul_smul, h₂, smul_inv_smul]
  have hequiv : ∀ (g : G) a b, T.Adj a b → ∀ y, π y = a →
      tpos (g • a) (g • b) (g • y) = g • tpos a b y := by
    intro g a b hab y hy
    set e := (h (g • a) (g • b))⁻¹ * g * h a b with he
    have h₁ : e • (cl a b).out.1 = (cl a b).out.1 := by
      rw [he, mul_smul, mul_smul, ha, inv_smul_eq_iff]
      conv_rhs => rw [← hcl g a b, ha]
    have h₂ : e • (cl a b).out.2 = (cl a b).out.2 := by
      rw [he, mul_smul, mul_smul, hb, inv_smul_eq_iff]
      conv_rhs => rw [← hcl g a b, hb]
    show h (g • a) (g • b) • f (cl (g • a) (g • b)) _ = g • h a b • f (cl a b) _
    rw [hcl, show (h (g • a) (g • b))⁻¹ • g • y = e • (h a b)⁻¹ • y by
      simp [he, mul_smul], heq _ (hout hab) e h₁ h₂ _ (hin hy)]
    simp [he, mul_smul]
  have hequiv' : ∀ (g : G) a b, T.Adj a b → ∀ y, π y = b →
      tneg (g • a) (g • b) (g • y) = g • tneg a b y := fun g a b hab y hy => by
    obtain ⟨h₁, h₂⟩ := hmap' a b hab y hy
    conv_lhs => rw [← h₂, ← hequiv g a b hab _ h₁]
    exact (hmap _ _ (hadj g hab) _ (by rw [hπ, h₁])).2
  refine ⟨fun a b => if pos a b then tpos a b else tneg b a, fun a b hab y hy => ?_,
    fun g a b y hab hy => ?_, fun i hi => ?_⟩
  · by_cases hp : pos a b
    · simp only [if_pos hp, if_neg ((hpos' a b hab).1 hp)]
      exact hmap a b hab y hy
    · have hp' : pos b a := by
        by_contra hn
        exact hp ((hpos' a b hab).2 hn)
      simp only [if_neg hp, if_pos hp']
      exact hmap' b a hab.symm y hy
  · by_cases hp : pos a b
    · simp only [if_pos hp, if_pos ((hpos g a b).2 hp)]
      exact hequiv g a b hab y hy
    · simp only [if_neg hp, if_neg (fun h' => hp ((hpos g a b).1 h'))]
      exact hequiv' g b a hab.symm y hy
  · obtain ⟨hor, hp⟩ := hστ i hi
    have hpj : tpos (p.getVert (σ i)) (p.getVert (τ i)) (x (σ i)) = x (τ i) := by
      have hadj' : T.Adj (p.getVert (σ i)) (p.getVert (τ i)) := by
        rcases hor with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
        exacts [p.adj_getVert_succ hi, (p.adj_getVert_succ hi).symm]
      show h _ _ • f _ _ = _
      rw [hpre _ (hout hadj') i hi rfl, smul_inv_smul]
    rcases hor with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] at hp hpj
    · simp only [if_pos hp]
      exact hpj
    · simp only [if_neg ((hpos' _ _ (p.adj_getVert_succ hi).symm).1 hp)]
      have h3 := (hmap _ _ (p.adj_getVert_succ hi).symm _ (hx _ hi)).2
      rwa [hpj] at h3

/-- An element is outside some normal subgroup of finite index when the path from a vertex to its
translate does not backtrack modulo the subgroups of the stabilisers. -/
theorem exists_normal_finiteIndex_notMem (hT : T.IsTree)
    (hadj : ∀ (g : G) {a b}, T.Adj a b → T.Adj (g • a) (g • b))
    (hinv : ∀ (g : G) a b, T.Adj a b → g • a = b → g • b ≠ a)
    (hK : ∀ v, ∀ g ∈ K v, g • v = v)
    (hconj : ∀ (g : G) v, ∀ x ∈ K v, g * x * g⁻¹ ∈ K (g • v))
    (hedge : ∀ a b, T.Adj a b → ∀ x ∈ K a, x • b = b → x ∈ K b) {M : ℕ} (hM : M ≠ 0)
    (hindex : ∀ v, ((K v).subgroupOf (stabilizer G v)).index ∣ M)
    {g : G} {r : V} (p : T.Walk r (g • r)) (hg : p.length = 0 → g ∉ K r)
    (hturn : ∀ i, i + 2 ≤ p.length → ∀ k ∈ K (p.getVert (i + 1)),
      k • p.getVert i ≠ p.getVert (i + 2)) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ g ∉ N := by
  obtain ⟨F, _, π, lab, hπ, hlab, hfin, hcard, hstab, hsurj⟩ :=
    exists_fibres K hK hconj hM hindex (Fin (p.length + 1))
  choose x hxπ hxlab using fun i : ℕ =>
    hsurj (p.getVert i) ⟨min i p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩
  obtain ⟨t, ht, hte, htp⟩ := exists_flat_family hadj hinv hedge hπ hfin hcard hstab p hturn x
    (fun i _ => hxπ i) lab hlab fun i hi j hj h => by
      simpa [hxlab, min_eq_left hi, min_eq_left hj] using h
  obtain ⟨N, hN₁, hN₂, hN₃⟩ :=
    exists_normal_finiteIndex_forall_section (t := t) hT hadj hπ hfin hte r
  refine ⟨N, hN₁, hN₂, fun hgN => ?_⟩
  have hx0 : π (x 0) = r := (hxπ 0).trans p.getVert_zero
  obtain ⟨s, hsr, hsπ, hs⟩ := exists_section ht hT hx0
  have hsi : ∀ i ≤ p.length, s (p.getVert i) = x i := by
    intro i hi
    induction i with
    | zero => rw [p.getVert_zero, hsr]
    | succ i ih =>
      rw [← hs _ _ (p.adj_getVert_succ hi), ih (Nat.le_of_succ_le hi), htp i hi]
  have hend : g • x 0 = x p.length := by
    rw [← hsr, hN₃ g hgN s hsπ hs, ← hsi p.length le_rfl, p.getVert_length]
  have hlen : p.length = 0 := by
    have := congrArg lab hend
    rw [hlab, hxlab, hxlab] at this
    simpa using (congrArg Fin.val this).symm
  rw [hlen] at hend
  exact hg hlen (hx0 ▸ (hstab _ g).1 hend)

end TreeAction
