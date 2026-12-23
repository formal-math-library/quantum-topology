/-
Left orders of the groups of graph manifolds and slopes that fit together.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeOrderRest
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeSlopeSets
import Canon.Lemmas.FurtherProofs.GraphManifold.ConeSlope
import Canon.Lemmas.FurtherProofs.GraphManifold.FilledInjective
import Canon.Lemmas.FurtherProofs.GraphManifold.FilledOrders
import Canon.Lemmas.FurtherProofs.GraphManifold.NodeInduction
import Canon.Lemmas.FurtherProofs.GraphManifold.TorusAmalgam
import Canon.Lemmas.FurtherProofs.GraphManifold.VertexExtension

/-!
# Left orders of graph manifold groups

The group of a reduced closed code with finite abelianisation is non-trivial and left-orderable
exactly when the tori of the code have slopes that fit together.  An order restricts to the groups
of all tori, and its slopes fit together at every node.  Conversely, if the slopes fit together,
orders with these slopes extend from a torus to each of the two sides, hence to the amalgam.

## Main definitions

* `GraphManifold.IsReducedAt`: the trees at a node are reduced.

## Main results

* `GraphManifold.Code.IsGroup.injective`: the boundary torus of a reduced tree is incompressible.
* `GraphManifold.Code.IsGroup.hasExtension`: orders of the boundary torus extend to the tree.
* `GraphManifold.Code.IsGroup.exists_isConeSlope`: every order has a slope of the tree.
* `GraphManifold.ClosedCode.IsGroup.leftOrderable_iff`: the theorem.
-/

open Group Function
open scoped OnePoint

noncomputable section

universe u v

namespace FurtherProofs.GraphManifold

/-- The trees `c i` at the tori of a pair of pants times the circle are reduced, and the gluings
`A i` attach the solid tori among them so that the fibre winds at least twice around the core. -/
def IsReducedAt (A : Fin 3 → Gluing) (c : Fin 3 → Option Code) : Prop :=
  ∀ i, ∀ s ∈ c i, s.IsReduced ∧ (A i).IsReduced s

variable {A : Fin 3 → Gluing} {c : Fin 3 → Option Code} {G : Type u} [Group G] {p : PantsGroup →* G}

/-- The meridians of the solid tori at a reduced node are exceptional. -/
theorem IsReducedAt.isExceptional (h : IsReducedAt A c) :
    ∀ j ∈ solidSlots c, IsExceptional (A j).meridian :=
  fun j hj => Gluing.isExceptional_meridian ((h j _ hj).2 rfl)

/-- The root of a reduced tree is a reduced node. -/
theorem Code.IsReduced.isReducedAt {A B : Gluing} {s t : Code}
    (hc : (Code.node A s B t).IsReduced) : IsReducedAt ![A, A, B] ![none, some s, some t] :=
  fun i s' hi => by
    fin_cases i <;> cases hi
    · exact ⟨hc.2.1, hc.1⟩
    · exact ⟨hc.2.2.2, hc.2.2.1⟩

/-- **The tori of a reduced node are incompressible**, apart from those that are filled. -/
theorem IsNodeGroup.injective (h : IsNodeGroup A c G p) (hc : IsReducedAt A c)
    (ih : ∀ i, ∀ s ∈ c i, s ≠ .solid → ∀ (S : Type u) [Group S] (f : Lattice →* S),
      s.IsGroup S f → Injective f) :
    ∀ i ∉ solidSlots c, Injective (p.comp (peripheral i)) :=
  h.induction (motive := fun _ _ p => ∀ i ∉ solidSlots c, Injective (p.comp (peripheral i)))
    (fun _ _ _ hp _ hi => hp.injective hc.isExceptional hi)
    fun i s hi hs _ S _ _ _ _ _ f _ _ hp hf hk j hj =>
      (hk.injective ((hp i (by simp [solidSlots, hi, hs])).comp (A i).hom_injective)
        (ih i s hi hs S f hf)).1.comp (hp j hj)

/-- The boundary torus of a reduced tree with a node is incompressible. -/
theorem Code.IsGroup.injective {c : Code} (hc : c.IsReduced) (h0 : c ≠ .solid) {G : Type u}
    [Group G] {ψ : Lattice →* G} (hG : c.IsGroup G ψ) : Injective ψ := by
  induction c generalizing G with
  | solid => exact absurd rfl h0
  | node A s B t hs ht =>
    obtain ⟨p, rfl, hp⟩ := hG.isNodeGroup
    refine hp.injective hc.isReducedAt (fun i s' hi h S _ f hf => ?_) 0 (by simp [solidSlots])
    fin_cases i <;> cases hi
    · exact hs hc.2.1 h hf
    · exact ht hc.2.2.2 h hf

/-- **Orders extend from the free tori of a reduced node**, if the slopes fit together there and
belong to the trees. -/
theorem IsNodeGroup.hasExtension (h : IsNodeGroup A c G p) (hc : IsReducedAt A c)
    {s : Fin 3 → OnePoint ℝ} (hs : IsCoherent (solidSlots c) s)
    (hsc : ∀ i, ∀ t ∈ c i, (A i).toGL • s i ∈ t.slopes False)
    (ih : ∀ i, ∀ t ∈ c i, t ≠ .solid → ∀ (S : Type u) [Group S] (f : Lattice →* S),
      t.IsGroup S f → ∀ r ∈ t.slopes False, ∃ 𝒩, HasExtension (fun _ : Unit => f) (fun _ => r) 𝒩) :
    ∃ 𝒩, HasExtension (fun i : {i // i ∉ solidSlots c} => p.comp (peripheral i))
      (fun i => s i) 𝒩 :=
  h.induction (motive := fun _ _ p => ∃ 𝒩, HasExtension
      (fun i : {i // i ∉ solidSlots c} => p.comp (peripheral i)) (fun i => s i) 𝒩)
    (fun _ _ _ hp => hp.hasExtension hc.isExceptional hs fun j hj =>
      isOnLine_meridian ((hc j _ hj).2 rfl) (hsc j _ hj))
    fun i t hi ht _ S _ _ _ _ _ f _ _ ⟨_, hp⟩ hf hk => by
      obtain ⟨_, hf'⟩ := ih i t hi ht S f hf _ (hsc i t hi)
      exact hp.amalgam (i := ⟨i, by simp [solidSlots, hi, ht]⟩) hf' hk

/-- The tori with a solid torus behind at the root of a tree. -/
theorem solidSlots_node (s t : Code) :
    {j : Fin 3 | j = 0 ∧ False ∨ j = 1 ∧ s = .solid ∨ j = 2 ∧ t = .solid} =
      solidSlots ![none, some s, some t] := by
  ext j
  fin_cases j <;> simp [solidSlots]

/-- **Orders extend from the boundary torus of a reduced tree with a node**, if they have one of its
slopes. -/
theorem Code.IsGroup.hasExtension {c : Code} (hc : c.IsReduced) (h0 : c ≠ .solid) {G : Type u}
    [Group G] {ψ : Lattice →* G} (hG : c.IsGroup G ψ) {r : OnePoint ℝ} (hr : r ∈ c.slopes False) :
    ∃ 𝒩, HasExtension (fun _ : Unit => ψ) (fun _ => r) 𝒩 := by
  induction c generalizing G r with
  | solid => exact absurd rfl h0
  | node A s B t hs ht =>
    obtain ⟨p, rfl, hp⟩ := hG.isNodeGroup
    obtain ⟨x, y, hx, hy, h⟩ := hr
    rw [solidSlots_node] at h
    obtain ⟨𝒩, hp'⟩ := hp.hasExtension hc.isReducedAt h (fun i s' hi => by
      fin_cases i <;> cases hi
      · exact hx
      · exact hy) fun i s' hi h S _ f hf r hr => by
      fin_cases i <;> cases hi
      · exact hs hc.2.1 h hf hr
      · exact ht hc.2.2.2 h hf hr
    let i₀ : {i // i ∉ solidSlots ![none, some s, some t]} := ⟨0, by simp [solidSlots]⟩
    exact ⟨𝒩, hp'.isPeripheral, fun _ => hp'.injective i₀, fun _ => hp'.mem i₀,
      fun _ => hp'.inv_mem i₀, fun _ => hp'.conesExtend i₀⟩

variable {Γ : Type v} [Group Γ] {P : Set Γ}

/-- **The slopes of an order fit together at every node** whose group is mapped to the ordered group
in a non-trivial way, if the order has a slope of each of the trees. -/
theorem IsNodeGroup.exists_isCoherent (h : IsNodeGroup A c G p) (hc : IsReducedAt A c)
    (hP : IsPositiveCone P) (f : G →* Γ) (hp : f.comp p ≠ 1)
    (ih : ∀ i, ∀ t ∈ c i, ∀ (S : Type u) [Group S] (ψ : Lattice →* S) (k : S →* Γ),
      t.IsGroup S ψ → ∃ r ∈ t.slopes False, IsConeSlope P (k.comp ψ) r) :
    ∃ s : Fin 3 → OnePoint ℝ, IsCoherent (solidSlots c) s ∧
      (∀ i, ∀ t ∈ c i, (A i).toGL • s i ∈ t.slopes False) ∧
        ∀ i, IsConeSlope P ((f.comp p).comp (peripheral i)) (s i) := by
  obtain ⟨S, _, g, k, -, hS, hk, -⟩ := h
  have h1 : ∀ i, ∃ r, IsConeSlope P ((f.comp p).comp (peripheral i)) r ∧
      ∀ t ∈ c i, (A i).toGL • r ∈ t.slopes False := fun i => by
    rcases hi : c i with _ | t
    · obtain ⟨r, hr⟩ := exists_isConeSlope hP ((f.comp p).comp (peripheral i))
      exact ⟨r, hr, by simp⟩
    · obtain ⟨r, hr, hr'⟩ := ih i t hi (S i) (g i) (f.comp (k i)) (hS i t hi)
      refine ⟨(A i).toGL⁻¹ • r, ?_, ?_⟩
      · rw [← isConeSlope_comp_gluing (A i), smul_inv_smul]
        rwa [MonoidHom.comp_assoc, hk i (by simp [hi])] at hr'
      · rintro t' ⟨⟩
        rwa [smul_inv_smul]
  choose s hs hs' using h1
  refine ⟨s, isCoherent_of_isConeSlope hP hp (fun j hj => ?_) hs, hs', hs⟩
  obtain ⟨e, he⟩ := hS j _ hj
  refine ⟨(A j).meridian, fun h0 => ?_, ?_⟩
  · simpa [h0] using (hc.isExceptional j hj).2
  · have h2 := DFunLike.congr_fun (hk j (by rw [hj]; simp)) (.ofAdd ![1, 0])
    simp only [MonoidHom.comp_apply] at h2 ⊢
    rw [Gluing.meridian, ← h2, he]
    simp

/-- **Every order has a slope of the tree**, for each group that receives the group of the tree. -/
theorem Code.IsGroup.exists_isConeSlope {c : Code} (hc : c.IsReduced) {G : Type u} [Group G]
    {ψ : Lattice →* G} (hG : c.IsGroup G ψ) (hP : IsPositiveCone P) (f : G →* Γ) :
    ∃ r ∈ c.slopes False, IsConeSlope P (f.comp ψ) r := by
  induction c generalizing G with
  | solid =>
    obtain ⟨e, he⟩ := hG
    exact ⟨_, rfl, isConeSlope_zero hP (by simp [he])⟩
  | node A s B t hs ht =>
    obtain ⟨p, rfl, hp⟩ := hG.isNodeGroup
    by_cases h1 : f.comp p = 1
    · obtain ⟨r, hr⟩ := (Code.node A s B t).nonempty_slopes
      refine ⟨r, hr, ?_⟩
      rw [← MonoidHom.comp_assoc, h1]
      exact isConeSlope_one hP r
    obtain ⟨σ, hσ, hσ', hσ''⟩ := hp.exists_isCoherent hc.isReducedAt hP f h1
      fun i s' hi S _ ψ k hS => by
        fin_cases i <;> cases hi
        · exact hs hc.2.1 hS k
        · exact ht hc.2.2.2 hS k
    refine ⟨σ 0, ⟨σ 1, σ 2, hσ' 1 s rfl, hσ' 2 t rfl, ?_⟩, hσ'' 0⟩
    rw [solidSlots_node]
    convert hσ using 1
    ext j
    fin_cases j <;> rfl

/-- **Left orders of graph manifold groups.**  The group of a reduced closed code with finite
abelianisation is non-trivial and left-orderable if and only if the tori of the code have slopes
that fit together. -/
theorem ClosedCode.IsGroup.leftOrderable_iff {c : ClosedCode} (hG : c.IsGroup G)
    (hc : c.IsReduced) [Finite (Abelianization G)] :
    Nontrivial G ∧ LeftOrderable G ↔ c.HasSlopes := by
  obtain ⟨L, C, r⟩ := c
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · obtain rfl : L = .solid := h1
    obtain rfl : r = .solid := h2
    exact iff_of_false (finite_not_leftOrderable_solid hG).1 (finite_not_leftOrderable_solid hG).2
  obtain _ | ⟨A, s, B, t⟩ := L
  · exact absurd rfl h1
  obtain ⟨p, hp⟩ := hG.isNodeGroup
  have hred : IsReducedAt ![C, A, B] ![some r, some s, some t] := fun i s' hi => by
    fin_cases i <;> cases hi
    · exact ⟨h4, h3⟩
    · exact ⟨h2.2.1, h2.1⟩
    · exact ⟨h2.2.2.2, h2.2.2.1⟩
  have hslope (ho : LeftOrderable G) (hp1 : p ≠ 1) : ∃ σ : Fin 3 → OnePoint ℝ,
      IsCoherent (solidSlots ![some r, some s, some t]) σ ∧
        ∀ i, ∀ c ∈ ![some r, some s, some t] i,
          ((![C, A, B] : Fin 3 → Gluing) i).toGL • σ i ∈ c.slopes False := by
    obtain ⟨P, hP⟩ := exists_isPositiveCone ho
    obtain ⟨σ, h5, h6, -⟩ := hp.exists_isCoherent hred hP (MonoidHom.id G) hp1
      fun i t' hi S _ ψ k hS => hS.exists_isConeSlope (hred i t' hi).1 hP k
    exact ⟨σ, h5, h6⟩
  rw [hasSlopes_node_iff]
  by_cases hF : solidSlots ![some r, some s, some t] = Set.univ
  · -- three solid tori
    have hm : ∀ j, ![some r, some s, some t] j = some .solid := fun j =>
      (hF ▸ Set.mem_univ j : j ∈ solidSlots ![some r, some s, some t])
    have hV : IsFilled Set.univ (fun i => (![C, A, B] i).meridian) p :=
      hp.induction (motive := fun _ _ p => IsFilled Set.univ (fun i => (![C, A, B] i).meridian) p)
        (fun _ _ _ h => by rwa [hF] at h)
        fun i s' hi hs' => absurd (Option.some.inj (hi.symm.trans (hm i))) hs'
    refine ⟨fun ⟨hn, ho⟩ => hslope ho ?_, fun ⟨σ, h5, h6⟩ => ?_⟩
    · rintro rfl
      obtain ⟨g, hg⟩ := exists_ne (1 : G)
      obtain ⟨x, hx⟩ := hV.surjective g
      exact hg hx.symm
    · rw [hF] at h5
      exact hV.leftOrderable_of_isCoherent (fun j => hred.isExceptional j (hm j)) h5 fun j =>
        isOnLine_meridian ((hred j _ (hm j)).2 rfl) (h6 j _ (hm j))
  · obtain ⟨i₀, hi₀⟩ := (Set.ne_univ_iff_exists_notMem _).1 hF
    refine ⟨fun ⟨hn, ho⟩ => hslope ho ?_, fun ⟨σ, h5, h6⟩ => ?_⟩
    · rintro rfl
      have hinj := hp.injective hred
        (fun i t' hi ht' S _ f hf => hf.injective (hred i t' hi).1 ht') i₀ hi₀
      have := @hinj (.ofAdd ![1, 0]) 1 rfl
      simpa using congrFun (congrArg Multiplicative.toAdd this) 0
    · obtain ⟨𝒩, h7⟩ := hp.hasExtension hred h5 h6 fun i t' hi ht' S _ f hf r hr =>
        hf.hasExtension (hred i t' hi).1 ht' hr
      exact h7.leftOrderable ⟨i₀, hi₀⟩

end FurtherProofs.GraphManifold
