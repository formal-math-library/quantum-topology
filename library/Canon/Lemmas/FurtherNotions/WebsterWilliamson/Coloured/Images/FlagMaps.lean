import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.LevelMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.SymmetricClasses

/-!
# Direct images and flags

Let a direct image of a constant sheaf come from the quotient stack of a web. If all strands are
divided, then this gives another direct image. We show that the inverse image of the former to the
latter is a monomorphism, since the indices can be split off one by one.

## Main definitions

* `FurtherNotions.WebsterWilliamson.IsMonoPull`: the inverse images along a map are monomorphisms.

## Main results

* `FurtherNotions.WebsterWilliamson.isMonoPull_fromFlags`: this holds, if all strands are divided.
-/

open CategoryTheory DerivedCategory Functor Limits Abelian WebsterWilliamson QuotientStack Web
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- The members of a basis are monomorphisms. -/
theorem IsImageBasis.mono {C : Type*} [Category* C] [Preadditive C] {ι : Type*} [Fintype ι]
    {M : ι → C} {N : C} {ξ : ∀ i, M i ⟶ N} (h : IsImageBasis (𝟭 C) ξ) (i : ι) : Mono (ξ i) := by
  classical
  refine ⟨fun {X} y y' hy ↦ ?_⟩
  have key (y : X ⟶ M i) : ∑ j, (Pi.single i y : ∀ j, X ⟶ M j) j ≫ ξ j = y ≫ ξ i := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, zero_comp]) (by simp),
      Pi.single_eq_same]
  exact Pi.single_injective i ((h X _).unique (key y) ((key y').trans hy.symm))

open Charts

variable {N : ℕ} {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {V V' V'' : Web N}

variable (k F ℓ) in
/-- The inverse images along a map of webs are monomorphisms, for all direct images of constant
sheaves that come from the target. -/
def IsMonoPull (f : V'.Hom V) : Prop :=
  ∀ (S : QuotientStack k) (ψ : Map (V.stack k) S) (hψ : ψ.IsSmooth) (U U' : OpenPart (V.stack k))
    (hf : (f.map k).IsSmooth) (b : ℤ),
    Mono (((⟨V.stack k, ψ, hψ, U, U'⟩ : ClosedOver S).fromPullback hf).pull F ℓ b)

/-- The inverse images along a composite of two maps of webs. -/
theorem IsMonoPull.comp {g : V'.Hom V} {f : V''.Hom V'} (hg : IsMonoPull k F ℓ g)
    (hf : IsMonoPull k F ℓ f) (hg' : (g.map k).IsSmooth) (hf' : (f.map k).IsSmooth) :
    IsMonoPull k F ℓ (g.comp f) := by
  intro S ψ hψ U U' h b
  have h₁ := hg S ψ hψ U U' hg' b
  have h₂ := hf S (ψ.comp (g.map k)) (Map.IsSmooth.comp @hψ @hg') (openPreimage (g.map k) U)
    (openPreimage (g.map k) U') hf' b
  have h₃ := ClosedOver.Hom.pull_comp_pull (F := F) (ℓ := ℓ)
    ((⟨V.stack k, ψ, hψ, U, U'⟩ : ClosedOver S).fromPullback hg')
    ((⟨V'.stack k, ψ.comp (g.map k), Map.IsSmooth.comp @hψ @hg', openPreimage (g.map k) U,
      openPreimage (g.map k) U'⟩ : ClosedOver S).fromPullback hf')
    ((⟨V.stack k, ψ, hψ, U, U'⟩ : ClosedOver S).fromPullback h) rfl b
  exact (congrArg Mono h₃).mp (@mono_comp _ _ _ _ _ _ h₁ _ h₂)

/-- If the inverse images along a composite are monomorphisms, then so are those along the map that
comes last. -/
theorem IsMonoPull.of_comp {g : V'.Hom V} {f : V''.Hom V'} (h : IsMonoPull k F ℓ (g.comp f))
    (hf : (f.map k).IsSmooth) : IsMonoPull k F ℓ g := by
  intro S ψ hψ U U' hg b
  have h₁ := h S ψ hψ U U' (Map.IsSmooth.comp @hg @hf) b
  have h₃ := ClosedOver.Hom.pull_comp_pull (F := F) (ℓ := ℓ)
    ((⟨V.stack k, ψ, hψ, U, U'⟩ : ClosedOver S).fromPullback hg)
    ((⟨V'.stack k, ψ.comp (g.map k), Map.IsSmooth.comp @hψ @hg, openPreimage (g.map k) U,
      openPreimage (g.map k) U'⟩ : ClosedOver S).fromPullback hf)
    ((⟨V.stack k, ψ, hψ, U, U'⟩ : ClosedOver S).fromPullback (Map.IsSmooth.comp @hg @hf)) rfl b
  exact @mono_of_mono_fac _ _ _ _ _ _ _ _ h₁ h₃

omit [Fintype k] in
/-- A strand can be cut in such a way that a given index is split off. -/
theorem exists_isSplit_fromRefined (x : V.Edge) (p : Fin N) :
    ∃ D : V.Edge → Set (Fin N), (V.fromRefined D).IsSplit x p :=
  ⟨fun y ↦ {q | y = x ∧ q = p},
    isSplit_fromRefined (fun i j _ ↦ by simp) fun y hy i j _ ↦ by simp [hy]⟩

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ)

variable {c} in
/-- If the powers of a Chern class are a basis, then the inverse image is a monomorphism. -/
theorem ClosedOver.Hom.IsSplit.mono_pull {S : QuotientStack k} {P Q : ClosedOver S} {f : P.Hom Q}
    {χ : Character P.source} {n : ℕ} (h : f.IsSplit c χ n) (b : ℤ) : Mono (f.pull F ℓ b) := by
  have h₁ := (h b (fun i : Fin (n + 1) ↦ b - (i : ℕ)) fun i ↦ sub_add_cancel b _).mono 0
  have h₂ := @mono_of_mono _ _ _ _ _ _ _ h₁
  have e : b - ((0 : Fin (n + 1)) : ℕ) = b := by simp
  exact e ▸ h₂

variable [IsAlgClosed F] (hN : ClosedBaseChange N k F ℓ)

include c hN

/-- If one index of a strand is split off, then the inverse images are monomorphisms. -/
theorem isMonoPull_fromRefined [Finite V.Vertex] [Finite V.Edge] {D : V.Edge → Set (Fin N)}
    {x : V.Edge} {p : Fin N} (h : (V.fromRefined D).IsSplit x p) :
    IsMonoPull k F ℓ (V.fromRefined D) := by
  intro S ψ hψ U U' hf b
  have hd : 0 < Fintype.card {q // V.edge x q = V.edge x p} := Fintype.card_pos_iff.2 ⟨⟨p, rfl⟩⟩
  exact (isSplit_fromPullback (c := c) (Q := ⟨V.stack k, ψ, hψ, U, U'⟩)
    (d := Fintype.card {q // V.edge x q = V.edge x p} - 1) rfl hf .rfl
      (fun b X m ↦ isExtBasis_of_card_eq c h (Nat.sub_add_cancel hd).symm _ b X m)
        fun U b ↦ hN V D U b).mono_pull b

/-- The indices of some strands can be split off, such that the inverse images are monomorphisms. -/
theorem exists_isMonoPull [Finite V.Vertex] [Finite V.Edge] {s : Finset (V.Edge × Fin N)}
    (hs : s.Nonempty) : ∃ (V' : Web N) (_ : Finite V'.Vertex) (_ : Finite V'.Edge) (g : V'.Hom V),
      Function.Injective g.vertex ∧ (∀ a p q, V.vertex a p = V.vertex a q →
        V'.vertex (g.vertex a) p = V'.vertex (g.vertex a) q) ∧
      (∀ a ∈ s, ∀ q, V'.edge (g.edge a.1) q = V'.edge (g.edge a.1) a.2 → q = a.2) ∧
      IsMonoPull k F ℓ g := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    obtain ⟨D, h⟩ := exists_isSplit_fromRefined a.1 a.2
    refine ⟨V.refined D, ‹Finite V.Vertex›, ‹Finite V.Edge›, V.fromRefined D, Function.injective_id,
      fun _ _ _ ↦ id, fun b hb q hq ↦ ?_, isMonoPull_fromRefined c hN h⟩
    obtain rfl := Finset.mem_singleton.1 hb
    exact ((h.edge_eq_iff _ _).1 hq).resolve_right fun h ↦ h.2.1 rfl
  | cons a s ha hs ih =>
    obtain ⟨V', _, _, g, hv, hv', he, hm⟩ := ih
    obtain ⟨D, h⟩ := exists_isSplit_fromRefined (g.edge a.1) a.2
    refine ⟨V'.refined D, ‹Finite V'.Vertex›, ‹Finite V'.Edge›, g.comp (V'.fromRefined D), hv, hv',
      fun b hb q hq ↦ ?_, hm.comp (isMonoPull_fromRefined c hN h) (g.isSmooth_map k hv hv')
        (V'.isSmooth_fromRefined D k)⟩
    obtain rfl | hb := Finset.mem_cons.1 hb
    · exact ((h.edge_eq_iff _ _).1 hq).resolve_right fun h ↦ h.2.1 rfl
    · exact he b hb q ((V'.fromRefined D).edge_eq _ _ _ hq)

/-- If all strands are divided, then the inverse images are monomorphisms. -/
theorem isMonoPull_fromFlags [Finite V.Vertex] [Finite V.Edge] [Nonempty V.Edge] [NeZero N] :
    IsMonoPull k F ℓ V.fromFlags := by
  have := Fintype.ofFinite V.Edge
  obtain ⟨V', _, _, g, hv, hv', he, hm⟩ :=
    exists_isMonoPull c hN (V := V) (Finset.univ_nonempty (α := V.Edge × Fin N))
  let r : V'.Hom V.flags :=
    { vertex := g.vertex
      edge := g.edge
      left_vertex := g.left_vertex
      right_vertex := g.right_vertex
      vertex_eq := g.vertex_eq
      edge_eq x i j h := he (x, j) (Finset.mem_univ _) i h }
  exact IsMonoPull.of_comp (f := r) hm (r.isSmooth_map k hv hv')

end FurtherNotions.WebsterWilliamson
