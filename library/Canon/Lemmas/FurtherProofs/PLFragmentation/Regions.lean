/-
Piecewise linear families of homeomorphisms modulo families supported in a region: they are deformed
to the identity as soon as regions can be enlarged near each point.
-/
import Canon.Lemmas.FurtherProofs.PLFragmentation.Fragmentation
import Mathlib.Order.Hom.Order

/-!
# Families of homeomorphisms modulo a region

Let `K` be a preorder of regions, each with an open set `O v` of a compact space `X`.  A *moved
region* is a region together with a piecewise linear family, over a simplex, of homeomorphisms of
`X` that starts at the identity.  Moved regions are compared by `(v, g) ≤ (v', g')` if `v ≤ v'` and
the families `g` and `g'` agree outside `O v'`.

The main result (`PLFamily.MovedRegion.eqvGen_rest`): finitely many moved regions are joined, by
a zigzag of monotone maps, to the same regions at rest, provided that near each point of `X` these
regions can be enlarged, monotonically, to contain a neighbourhood of the point.
-/

open Set Filter Topology

namespace PLFamily

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] {J : Type*}
  [Fintype J] [DecidableEq J] {K : Type*} [Preorder K]

/-- A region together with a piecewise linear family of homeomorphisms, over the standard simplex
with vertices `J`, that is the identity at the vertex `j₀` and fixes the points of `A`. -/
@[ext]
structure MovedRegion (O : K →o Set X) (ι : X → V) (j₀ : J) (A : Set X) where
  /-- The region. -/
  region : K
  /-- The family of homeomorphisms. -/
  family : families (Subtype.val : stdSimplex ℝ J → J → ℝ) ι
  /-- The family starts at the identity. -/
  apply_vertex : ∀ x, family.1 (stdSimplex.vertex j₀, x) = (stdSimplex.vertex j₀, x)
  /-- The family fixes the points of `A`. -/
  apply_of_mem : ∀ x ∈ A, ∀ q, family.1 (q, x) = (q, x)

namespace MovedRegion

variable {O : K →o Set X} {ι : X → V} {j₀ : J} {A : Set X}

/-- A moved region is below another one if the region is and the families agree outside the larger
region. -/
instance : Preorder (MovedRegion O ι j₀ A) where
  le a b := a.region ≤ b.region ∧ ∀ q, ∀ x ∉ O b.region, a.family.1 (q, x) = b.family.1 (q, x)
  le_refl a := ⟨le_rfl, fun _ _ _ => rfl⟩
  le_trans a b c hab hbc := ⟨hab.1.trans hbc.1, fun q x hx =>
    (hab.2 q x fun h => hx (O.monotone hbc.1 h)).trans (hbc.2 q x hx)⟩

theorem le_def {a b : MovedRegion O ι j₀ A} : a ≤ b ↔ a.region ≤ b.region ∧
    ∀ q, ∀ x ∉ O b.region, a.family.1 (q, x) = b.family.1 (q, x) :=
  Iff.rfl

variable (O ι j₀ A) in
/-- The region of a moved region, which is its position at the vertex `j₀`. -/
def regionHom : MovedRegion O ι j₀ A →o K :=
  ⟨region, fun _ _ h => h.1⟩

variable (O ι j₀ A) in
/-- A region at rest. -/
def rest : K →o MovedRegion O ι j₀ A :=
  ⟨fun v => ⟨v, 1, fun _ => rfl, fun _ _ _ => rfl⟩, fun _ _ h => ⟨h, fun _ _ _ => rfl⟩⟩

/-- Finitely many moved regions are joined to the same regions at rest by a zigzag of monotone maps,
if near each point the regions can be enlarged monotonically to contain a neighbourhood, up to
points of `A`. -/
theorem eqvGen_rest [CompactSpace X] [FiniteDimensional ℝ V] (hι : IsEmbedding ι) {F : Type*}
    [Finite F] [Preorder F] (φ : F →o MovedRegion O ι j₀ A)
    (h : ∀ p : X, ∃ D ∈ 𝓝 p, ∃ e : F →o K, ∀ a, (φ a).region ≤ e a ∧ D ⊆ O (e a) ∪ A) :
    Relation.EqvGen (· ≤ ·) φ ((rest O ι j₀ A).comp ((regionHom O ι j₀ A).comp φ)) := by
  choose D hD e he using h
  obtain ⟨m, s, -, -, hs0, hsm, -, hstep, hfam⟩ := exists_steps hι (U := fun p => interior (D p))
    (fun p => isOpen_interior) (fun p => ⟨p, mem_interior_iff_mem_nhds.2 (hD p)⟩) j₀
    fun a => (φ a).family
  choose Ψ hΨ using hfam
  have hvert : ∀ i a x, (Ψ i a).1 (stdSimplex.vertex j₀, x) = (stdSimplex.vertex j₀, x) :=
    fun i a x => by rw [hΨ, contraction_vertex, (φ a).apply_vertex]
  have hfix : ∀ i a, ∀ x ∈ A, ∀ q, (Ψ i a).1 (q, x) = (q, x) :=
    fun i a x hx q => by rw [hΨ, (φ a).apply_of_mem x hx]
  let Z : ℕ → (r : F →o K) → (∀ a, (φ a).region ≤ r a) → F →o MovedRegion O ι j₀ A :=
    fun i r hr => ⟨fun a => ⟨r a, Ψ i a, hvert i a, hfix i a⟩, fun a b hab =>
      ⟨r.monotone hab, fun q x hx => by
        rw [hΨ, hΨ, (φ.monotone hab).2 _ x fun h => hx (O.monotone (hr b) h)]⟩⟩
  let r₀ : F →o K := (regionHom O ι j₀ A).comp φ
  have hall : ∀ i ≤ m, Relation.EqvGen (· ≤ ·) (Z i r₀ fun _ => le_rfl)
      ((rest O ι j₀ A).comp r₀) := fun i hi => by
    induction i with
    | zero =>
      have h0 : Z 0 r₀ (fun _ => le_rfl) = (rest O ι j₀ A).comp r₀ := by
        refine OrderHom.ext _ _ (funext fun a => MovedRegion.ext rfl (Subtype.ext
          (Homeomorph.ext fun z => ?_)))
        change (Ψ 0 a).1 (z.1, z.2) = z
        rw [hΨ, hs0, contraction_zero, (φ a).apply_vertex]
      exact h0 ▸ Relation.EqvGen.refl _
    | succ i ih =>
      obtain ⟨p, hp⟩ := hstep i hi
      have h1 : Z i r₀ (fun _ => le_rfl) ≤ Z i (e p) fun a => (he p a).1 :=
        fun a => ⟨(he p a).1, fun _ _ _ => rfl⟩
      have h2 : Z (i + 1) r₀ (fun _ => le_rfl) ≤ Z i (e p) fun a => (he p a).1 :=
        fun a => ⟨(he p a).1, fun q x hx => by
          change (Ψ (i + 1) a).1 (q, x) = (Ψ i a).1 (q, x)
          by_cases hA : x ∈ A
          · rw [hfix _ _ x hA, hfix _ _ x hA]
          · rw [hΨ, hΨ, hp x fun h => ((he p a).2 (interior_subset h)).elim hx hA]⟩
      exact ((Relation.EqvGen.rel _ _ h2).trans _ _ _ (Relation.EqvGen.rel _ _ h1).symm).trans
        _ _ _ (ih (Nat.le_of_succ_le hi))
  have hm : Z m r₀ (fun _ => le_rfl) = φ := by
    refine OrderHom.ext _ _ (funext fun a => MovedRegion.ext rfl (Subtype.ext
      (Homeomorph.ext fun z => ?_)))
    change (Ψ m a).1 (z.1, z.2) = _
    rw [hΨ, hsm, contraction_one, mk_snd_apply]
  exact hm ▸ hall m le_rfl

end MovedRegion

end PLFamily
