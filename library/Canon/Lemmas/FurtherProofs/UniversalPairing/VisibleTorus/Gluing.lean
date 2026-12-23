/-
Finite quotients of vertex groups of a tree of tori that agree on edges.
-/
import Canon.Lemmas.GroupTheory.TreeSeparability.Points
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Assembly
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Kinds

/-!
# Finite quotients that see one edge

A group acts on a tree of tori.  A finite quotient of the group of a vertex that kills all edges
but one extends to the whole group if, on this edge, it has the kernel of a finite quotient of the
other vertex group, which kills the other edges there.

## Main results

* `UniversalPairing.IsTorusTree.exists_normal_of_vertices`: quotients at several vertices.
* `UniversalPairing.IsTorusTree.exists_normal_of_edge`: quotients at the ends of an edge.
* `UniversalPairing.IsTorusTree.exists_normal_of_leaf`: an edge to a leaf.
-/

open MulAction

namespace UniversalPairing

variable {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V}

/-- A group acts on a tree of tori with finitely many orbits of vertices. -/
theorem IsTorusTree.finite_quotient (hT : IsTorusTree X T) : Finite (orbitRel.Quotient X V) := by
  by_cases h : ∃ a b, T.Adj a b
  · obtain ⟨a, b, hab⟩ := h
    obtain ⟨s, hs⟩ := hT.finite_edges
    refine .of_surjective (fun d : s => (Quotient.mk'' d.1.1 : orbitRel.Quotient X V)) fun q => ?_
    induction q using Quotient.inductionOn' with | h v => ?_
    obtain ⟨w, hw⟩ := exists_adj_of_connected hT.isTree.connected hab v
    obtain ⟨g, hg⟩ := hs v w hw
    exact ⟨⟨_, hg⟩, Quotient.sound' ⟨g, rfl⟩⟩
  · have := subsingleton_of_connected hT.isTree.connected h
    exact Quotient.finite _

/-- The edges at a vertex of a tree of tori form finitely many orbits. -/
theorem IsTorusTree.exists_finite_neighbors (hT : IsTorusTree X T) (a : V) :
    ∃ B : Set V, B.Finite ∧ ∀ b, T.Adj a b → ∃ g : X, g • a = a ∧ g • b ∈ B := by
  classical
  obtain ⟨s, hs⟩ := hT.finite_edges
  have hex : ∀ d : V × V, ∃ c : V, ∀ b, T.Adj a b → (∃ g : X, (g • a, g • b) = d) →
      ∃ g : X, g • a = a ∧ g • b = c := fun d => by
    by_cases h : ∃ b, T.Adj a b ∧ ∃ g : X, (g • a, g • b) = d
    · obtain ⟨c, -, g, rfl⟩ := h
      exact ⟨c, fun b _ ⟨k, hk⟩ => ⟨g⁻¹ * k,
        (mul_smul _ _ _).trans (inv_smul_eq_iff.2 (congrArg Prod.fst hk)),
        (mul_smul _ _ _).trans (inv_smul_eq_iff.2 (congrArg Prod.snd hk))⟩⟩
    · exact ⟨a, fun b hb hg => (h ⟨b, hb, hg⟩).elim⟩
  choose c hc using hex
  refine ⟨c '' s, s.finite_toSet.image c, fun b hb => ?_⟩
  obtain ⟨g, hg⟩ := hs a b hb
  obtain ⟨k, hk, hkb⟩ := hc _ b hb ⟨g, rfl⟩
  exact ⟨k, hk, hkb ▸ ⟨_, hg, rfl⟩⟩

/-- **Gluing.**  Normal subgroups of finite index of the groups of some vertices, in different
orbits, that agree on the edges between them and contain the other edges, contain the elements of a
normal subgroup of finite index that fix the vertices. -/
theorem IsTorusTree.exists_normal_of_vertices (hT : IsTorusTree X T) {ι : Type*} {p : ι → V}
    (hp : ∀ i j, ∀ g : X, g • p i = p j → i = j) {K : ι → Subgroup X}
    (hK : ∀ i, K i ≤ stabilizer X (p i)) (hKi : ∀ i, (K i).relIndex (stabilizer X (p i)) ≠ 0)
    (hKn : ∀ i, ∀ h ∈ stabilizer X (p i), ∀ x ∈ K i, h * x * h⁻¹ ∈ K i)
    (hedge : ∀ j a, T.Adj (p j) a → ∀ x ∈ stabilizer X (p j) ⊓ stabilizer X a,
      (∀ i, ∀ g : X, g • p i = a → g⁻¹ * x * g ∈ K i) → x ∈ K j) :
    ∃ N : Subgroup X, N.Normal ∧ N.FiniteIndex ∧ ∀ i, N ⊓ stabilizer X (p i) ≤ K i := by
  have := hT.finite_quotient
  let M : V → Subgroup X := fun a =>
    stabilizer X a ⊓ ⨅ (i : ι) (g : X) (_ : g • p i = a), (K i).map (MulAut.conj g).toMonoidHom
  have hconj : ∀ {i : ι} {g x : X}, x ∈ (K i).map (MulAut.conj g).toMonoidHom ↔
      g⁻¹ * x * g ∈ K i := fun {i g x} => by
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  have hmem : ∀ a x, x ∈ M a ↔ x • a = a ∧ ∀ i, ∀ g : X, g • p i = a → g⁻¹ * x * g ∈ K i :=
    fun a x => by
      simp only [M, Subgroup.mem_inf, Subgroup.mem_iInf, mem_stabilizer_iff, hconj]
  have hMi : ∀ a, (M a).relIndex (stabilizer X a) ≠ 0 := fun a => by
    by_cases h : ∃ i, ∃ g : X, g • p i = a
    · obtain ⟨i, g, rfl⟩ := h
      have hle : (K i).map (MulAut.conj g).toMonoidHom ≤ M (g • p i) := fun x hx => by
        have hx' := hconj.1 hx
        refine (hmem _ _).2 ⟨?_, fun j k hk => ?_⟩
        · have h1 : (g⁻¹ * x * g) • p i = p i := hK i hx'
          rwa [mul_smul, mul_smul, inv_smul_eq_iff] at h1
        · obtain rfl : j = i := hp j i (g⁻¹ * k) (by rw [mul_smul, hk, inv_smul_smul])
          have h2 := hKn j (k⁻¹ * g) (by
            rw [mem_stabilizer_iff, mul_smul, ← hk, inv_smul_smul]) _ hx'
          simpa [mul_assoc] using h2
      refine fun h0 => hKi i ?_
      have h1 := Subgroup.relIndex_eq_zero_of_le_left hle h0
      rw [stabilizer_smul_eq_stabilizer_map_conj] at h1
      erw [Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj g).injective] at h1
      exact h1
    · push Not at h
      rw [show M a = stabilizer X a from le_antisymm inf_le_left fun x hx =>
        (hmem _ _).2 ⟨hx, fun i g hg => (h i g hg).elim⟩, Subgroup.relIndex_self]
      exact one_ne_zero
  have hMc : ∀ (g : X) a, ∀ x ∈ M a, g * x * g⁻¹ ∈ M (g • a) := fun g a x hx => by
    obtain ⟨hx, hx'⟩ := (hmem _ _).1 hx
    refine (hmem _ _).2 ⟨by rw [mul_smul, mul_smul, inv_smul_smul, hx], fun i k hk => ?_⟩
    have h1 := hx' i (g⁻¹ * k) (by rw [mul_smul, hk, inv_smul_smul])
    simpa [mul_assoc] using h1
  have hMe : ∀ a b, T.Adj a b → ∀ x ∈ M a, x • b = b → x ∈ M b := fun a b hab x hx hxb => by
    obtain ⟨hx, hx'⟩ := (hmem _ _).1 hx
    refine (hmem _ _).2 ⟨hxb, fun j k hk => ?_⟩
    subst hk
    refine hedge j (k⁻¹ • a) (by simpa using hT.smul_adj k⁻¹ hab.symm) _
      (Subgroup.mem_inf.2 ⟨?_, ?_⟩) fun i g hg => ?_
    · rw [mem_stabilizer_iff, mul_smul, mul_smul, hxb, inv_smul_smul]
    · rw [mem_stabilizer_iff, mul_smul, mul_smul, smul_inv_smul, hx]
    · have h1 := hx' i (k * g) (by rw [mul_smul, hg, smul_inv_smul])
      simpa [mul_assoc] using h1
  obtain ⟨N, hN₁, hN₂, hN⟩ := hT.isTree.exists_normal_of_compatible (fun g _ _ h => hT.smul_adj g h)
    (fun g _ _ h => hT.smul_ne g h) hT.exists_finite_neighbors (fun a => inf_le_left) hMi hMc hMe
  refine ⟨N, hN₁, hN₂, fun i x hx => ?_⟩
  simpa using ((hmem _ _).1 (hN _ hx)).2 i 1 (one_smul X _)

/-- The kernel of a finite quotient of a stabiliser has finite index in it. -/
theorem relIndex_map_ker_ne_zero {v : V} {D : Type*} [Group D] [Finite D]
    (f : stabilizer X v →* D) :
    (f.ker.map (stabilizer X v).subtype).relIndex (stabilizer X v) ≠ 0 := by
  rw [Subgroup.relIndex, Subgroup.subgroupOf,
    Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)]
  exact Subgroup.FiniteIndex.index_ne_zero

/-- The members of the kernel of a homomorphism of a stabiliser. -/
theorem mem_map_ker_iff {v : V} {D : Type*} [Group D] {f : stabilizer X v →* D} {x : X}
    (hx : x ∈ stabilizer X v) : x ∈ f.ker.map (stabilizer X v).subtype ↔ f ⟨x, hx⟩ = 1 :=
  ⟨fun ⟨y, hy, e⟩ => by rwa [show (⟨x, hx⟩ : stabilizer X v) = y from Subtype.ext e.symm],
    fun h => ⟨⟨x, hx⟩, h, rfl⟩⟩

/-- The kernel of a homomorphism of a stabiliser is normal in it. -/
theorem conj_mem_map_ker {v : V} {D : Type*} [Group D] {f : stabilizer X v →* D} {h x : X}
    (hh : h ∈ stabilizer X v) (hx : x ∈ f.ker.map (stabilizer X v).subtype) :
    h * x * h⁻¹ ∈ f.ker.map (stabilizer X v).subtype := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨⟨h, hh⟩ * y * ⟨h, hh⟩⁻¹, f.normal_ker.conj_mem y hy _, rfl⟩

/-- **Finite quotients at the ends of an edge.**  A finite quotient of a vertex group that kills all
edges but one extends to the whole group if, on this edge, it has the kernel of a finite quotient of
the other vertex group that kills the other edges there. -/
theorem IsTorusTree.exists_normal_of_edge (hT : IsTorusTree X T) {v b : V}
    (hne : ∀ g : X, g • v ≠ b) {D E : Type*} [Group D] [Finite D] [Group E] [Finite E]
    (f : stabilizer X v →* D) (χ : stabilizer X b →* E)
    (hf : ∀ c, T.Adj v c → (∀ k ∈ stabilizer X v, k • b ≠ c) →
      ∀ x : stabilizer X v, (x : X) • c = c → f x = 1)
    (hχ : ∀ c, T.Adj b c → (∀ k ∈ stabilizer X b, k • v ≠ c) →
      ∀ x : stabilizer X b, (x : X) • c = c → χ x = 1)
    (h : ∀ (x : stabilizer X v) (y : stabilizer X b), (x : X) = y → (f x = 1 ↔ χ y = 1)) :
    ∃ N : Subgroup X, N.Normal ∧ N.FiniteIndex ∧ ∀ x : stabilizer X v, (x : X) ∈ N → f x = 1 := by
  obtain ⟨N, hN₁, hN₂, hN⟩ := hT.exists_normal_of_vertices (p := fun i : Bool => cond i v b)
    (K := fun i => cond i (f.ker.map (stabilizer X v).subtype) (χ.ker.map (stabilizer X b).subtype))
    (fun i j g hg => by
      cases i <;> cases j
      · rfl
      · exact (hne g⁻¹ (inv_smul_eq_iff.2 hg.symm)).elim
      · exact (hne g hg).elim
      · rfl)
    (fun i => by cases i <;> exact Subgroup.map_subtype_le _)
    (fun i => by cases i <;> exact relIndex_map_ker_ne_zero _)
    (fun i k hk x hx => by cases i <;> exact conj_mem_map_ker hk hx)
    fun j a ha x hx hall => by
      cases j
      · by_cases hk : ∃ k ∈ stabilizer X b, k • v = a
        · obtain ⟨k, hk, rfl⟩ := hk
          have h1 := hall true k rfl
          have h2 : k⁻¹ * x * k ∈ stabilizer X b := mul_mem (mul_mem (inv_mem hk) hx.1) hk
          have h3 := Subgroup.map_subtype_le _ h1
          have h4 := (h ⟨_, h3⟩ ⟨_, h2⟩ rfl).1 ((mem_map_ker_iff h3).1 h1)
          have h5 := conj_mem_map_ker hk ((mem_map_ker_iff h2).2 h4)
          rwa [show k * (k⁻¹ * x * k) * k⁻¹ = x by group] at h5
        · push Not at hk
          exact (mem_map_ker_iff hx.1).2 (hχ a ha hk _ hx.2)
      · by_cases hk : ∃ k ∈ stabilizer X v, k • b = a
        · obtain ⟨k, hk, rfl⟩ := hk
          have h1 := hall false k rfl
          have h2 : k⁻¹ * x * k ∈ stabilizer X v := mul_mem (mul_mem (inv_mem hk) hx.1) hk
          have h3 := Subgroup.map_subtype_le _ h1
          have h4 := (h ⟨_, h2⟩ ⟨_, h3⟩ rfl).2 ((mem_map_ker_iff h3).1 h1)
          have h5 := conj_mem_map_ker hk ((mem_map_ker_iff h2).2 h4)
          rwa [show k * (k⁻¹ * x * k) * k⁻¹ = x by group] at h5
        · push Not at hk
          exact (mem_map_ker_iff hx.1).2 (hf a ha hk _ hx.2)
  exact ⟨N, hN₁, hN₂, fun x hx => (mem_map_ker_iff x.2).1 (hN true ⟨hx, x.2⟩)⟩

/-- **An edge to a leaf.**  A finite quotient of a vertex group that kills all edges but one, which
ends in a leaf, extends to the whole group. -/
theorem IsTorusTree.exists_normal_of_leaf (hT : IsTorusTree X T) {v b : V}
    (hne : ∀ g : X, g • v ≠ b) (hb : ∀ c, T.Adj b c → c = v) (hbv : stabilizer X b ≤ stabilizer X v)
    {D : Type*} [Group D] [Finite D] (f : stabilizer X v →* D)
    (hf : ∀ c, T.Adj v c → (∀ k ∈ stabilizer X v, k • b ≠ c) →
      ∀ x : stabilizer X v, (x : X) • c = c → f x = 1) :
    ∃ N : Subgroup X, N.Normal ∧ N.FiniteIndex ∧ ∀ x : stabilizer X v, (x : X) ∈ N → f x = 1 :=
  hT.exists_normal_of_edge hne f (f.comp (Subgroup.inclusion hbv)) hf
    (fun c hc hk => (hk 1 (one_mem _) (by rw [one_smul, hb c hc])).elim)
    fun x y hxy => by rw [show x = Subgroup.inclusion hbv y from Subtype.ext hxy]; rfl

end UniversalPairing
