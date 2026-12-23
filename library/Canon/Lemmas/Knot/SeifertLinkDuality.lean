/-
Duality for an oriented surface bounded by a link, and the Alexander module of a Seifert matrix.
-/
import Canon.Lemmas.Alexander.LinkDuality
import Canon.Lemmas.Alexander.SeifertQuotient
import Canon.Lemmas.GroupTheory.AbelianizationNormalClosure
import Canon.Lemmas.Knot.SeifertLinkPairing
import Canon.Lemmas.Knot.SeifertSymplecticLink

/-!
# Duality for an oriented surface bounded by a link

Let `F` be a compact connected oriented surface in `ℝ³` bounded by a link `L` with `q + 1`
components, and `U` the complement of `F` in the complement of `L`.  This file proves that the
linking numbers with the curves of a basis of the first homology of `F` identify the first
homology of `U` with a free abelian group, and draws the consequences for a Seifert matrix `A`
of `L`.

The proof applies the algebra of `Canon/Lemmas/Alexander/LinkDuality.lean`
(`Alexander.duality_of_linking_matrix`) to one family of curves of `F`: the given curves, for
every component `i₀` of `L` a system of curves crossing in pairs that generates the first
homology of `F` together with the components other than `i₀`
(`Knot.exists_symplectic_curves_of_link`), and the components of `L` themselves.  The
antisymmetrised linking form is unimodular on each system
(`Knot.exists_eventually_pushOff_sub_eq_fromBlocks`) and symmetric between a curve of a system
and a component of `L` (`Knot.eventually_curveLinkingNumber_pushOff_comm`).

## Main results

* `Knot.IsSeifertMatrix.IsOrientedSurface.exists_module_linking_ker`,
  `Knot.IsSeifertMatrix.IsOrientedSurface.exists_module_linking`: the duality, with the
  presentation of the Alexander module; in the first the map to the module is that of the
  inclusion.
* `Knot.IsSeifertMatrix.exists_surjective_isPresentationMatrix`: for a Seifert matrix `A` of `L`,
  a surjection `φ` of the group of `L` onto the integers, of value `±1` on given meridians, whose
  Alexander module is presented by `T A - Aᵀ`.
* `Knot.IsSeifertMatrix.IsOrientedSurface.exists_basis_smooth_loops`: the first homology of `F`
  has a basis of smooth closed curves.
-/

open scoped Manifold ContDiff Topology LaurentPolynomial Matrix
open LaurentPolynomial Metric Set Multiplicative

noncomputable section

namespace Knot.IsSeifertMatrix.IsOrientedSurface

variable {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **Duality for an oriented surface bounded by a link.**  Let `F` be a compact connected
oriented surface in `ℝ³` with oriented boundary the link `L` of `q + 1` components and positive
unit normal field `ν`; let `U` be the complement of `F` in the complement of `L`.  Let `a i` be
smooth closed curves of `F`, represented by elements `g i` of the fundamental group of `F`, with
linking numbers `S i j = lk (a i, a j⁺)`.  Then there are a point `u₀` of `U`, a surjection `φ`
of the group of `L` at `u₀` onto the integers, an additive map `κ` from the abelianised group of
`U` to the Alexander module of `φ`, push-off homomorphisms `Ip`, `Im` from the abelianised group
of `F` to that of `U` and a homomorphism `ℓ` from the abelianised group of `U` to `ℤ^r` such that

* `ℓ (Ip [g j]) i = S i j` and `ℓ (Im [g j]) i = S j i`;
* `κ (Im x) = T • κ (Ip x)` for every class `x` of `F`, and the Alexander module is universal
  with this property;
* if elements `μ k` of the group of `L`, one for each component, have linking number `±1` with
  their own component and `0` with the others, then `φ (μ k) = ±1` for every `k`; if moreover
  the `μ k` normally generate the group of `L` and the classes `[g i]` form a basis of the
  abelianised group of `F`, then `ℓ` is bijective;
* the abelianised group of `F` has a basis made of the classes of smooth closed curves of
  `F`. -/
theorem exists_module_linking_ker {q : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (q + 1)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) (x₀ : F) {r : ℕ} (a : Fin r → C(Circle, F))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (g : Fin r → FundamentalGroup F x₀)
    (hrep : ∀ i, FundamentalGroup.RepresentsLoop (g i) (a i))
    (S : Matrix (Fin r) (Fin r) ℤ)
    (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
      S i j = curveLinkingNumber (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (IsSeifertMatrix.pushOff ν ε fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))) :
    ∃ (u₀ : ↥(cutOpen F L.carrier))
      (φ : FundamentalGroup ↥(L.carrier)ᶜ (u₀ : ↥(L.carrier)ᶜ) →* Multiplicative ℤ)
      (hφ : Function.Surjective φ)
      (hφU : ∀ γ : FundamentalGroup ↥(cutOpen F L.carrier) u₀,
        FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ u₀ γ ∈ φ.ker)
      (κ : Additive (Abelianization (FundamentalGroup ↥(cutOpen F L.carrier) u₀)) →+
        Alexander.Module φ hφ)
      (Ip Im : Additive (Abelianization (FundamentalGroup F x₀)) →+
        Additive (Abelianization (FundamentalGroup ↥(cutOpen F L.carrier) u₀)))
      (ℓ : Additive (Abelianization (FundamentalGroup ↥(cutOpen F L.carrier) u₀)) →+
        (Fin r → ℤ)),
      (∀ γ, κ (Additive.ofMul (Abelianization.of γ)) = Alexander.Module.mk φ hφ ⟨_, hφU γ⟩) ∧
      (∀ i j, ℓ (Ip (Additive.ofMul (Abelianization.of (g j)))) i = S i j) ∧
      (∀ i j, ℓ (Im (Additive.ofMul (Abelianization.of (g j)))) i = S j i) ∧
      (∀ x, κ (Im x) = (T 1 : ℤ[T;T⁻¹]) • κ (Ip x)) ∧
      (∀ (M : Type) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]
        (f : Additive (Abelianization (FundamentalGroup ↥(cutOpen F L.carrier) u₀)) →+ M),
        (∀ x, f (Im x) = (T 1 : ℤ[T;T⁻¹]) • f (Ip x)) →
          ∃! G : Alexander.Module φ hφ →ₗ[ℤ[T;T⁻¹]] M, ∀ y, G (κ y) = f y) ∧
      (∀ μ : Fin (q + 1) → FundamentalGroup ↥(L.carrier)ᶜ (u₀ : ↥(L.carrier)ᶜ),
        (∀ k, L.componentLinkingHom k (u₀ : ↥(L.carrier)ᶜ) (μ k) = Multiplicative.ofAdd 1 ∨
          L.componentLinkingHom k (u₀ : ↥(L.carrier)ᶜ) (μ k) = Multiplicative.ofAdd (-1)) →
        (∀ i k, i ≠ k → L.componentLinkingHom k (u₀ : ↥(L.carrier)ᶜ) (μ i) = 1) →
          (∀ k, φ (μ k) = Multiplicative.ofAdd 1 ∨ φ (μ k) = Multiplicative.ofAdd (-1)) ∧
          (Subgroup.closure (Set.range fun k => Abelianization.of (μ k)) = ⊤ →
            ∀ b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))),
              (∀ i, b i = Additive.ofMul (Abelianization.of (g i))) → Function.Bijective ℓ)) ∧
      ∃ (g₀ : ℕ) (c : (Fin g₀ ⊕ Fin g₀) ⊕ Fin q → C(Circle, F))
        (γ : (Fin g₀ ⊕ Fin g₀) ⊕ Fin q → FundamentalGroup F x₀)
        (b : Module.Basis ((Fin g₀ ⊕ Fin g₀) ⊕ Fin q) ℤ
          (Additive (Abelianization (FundamentalGroup F x₀)))),
        (∀ s, ContDiff ℝ ∞ fun t : ℝ => (c s (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
        (∀ s, FundamentalGroup.RepresentsLoop (γ s) (c s)) ∧
        ∀ s, b s = Additive.ofMul (Abelianization.of (γ s)) := by
  classical
  have h' := h
  obtain ⟨⟨g₀, hType⟩, hint, hedge, hν, hunit, ho⟩ := h
  have ho' : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0 :=
    fun γ w hγ hw => (ho γ w hγ hw).1
  have hF : IsCompact F := isCompact_iff_compactSpace.2 hType.compactSpace
  have hCF : L.carrier ⊆ F := fun p hp => IsSurfaceWithEdgeAt.mem (hedge p hp) hp
  have hFconn : ConnectedSpace F := hType.connectedSpace
  have hFpc : PathConnectedSpace F := pathConnectedSpace_of_surface hint hedge
  have hLF : ∀ i t, L i t ∈ F := fun i t => hCF (Set.mem_iUnion.2 ⟨i, t, rfl⟩)
  -- the boundary loops
  have hdl : ∀ i : Fin (q + 1), ∃ d : C(Circle, F),
      ∀ t : ℝ, (d (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = L i t := by
    intro i
    obtain ⟨d, hd⟩ := exists_circleMap_of_periodic (X := F) (f := fun t => ⟨L i t, hLF i t⟩)
      ((L.contDiff i).continuous.subtype_mk _) (fun t => Subtype.ext (L.periodic i t))
    exact ⟨d, fun t => congrArg Subtype.val (hd t)⟩
  choose dl hdl using hdl
  -- the curve systems, one for every omitted component
  choose α β hαsm hβsm hαoff hβoff hcross hdisj hgenB using
    fun i₀ : Fin (q + 1) => exists_symplectic_curves_of_link L hint hedge hType i₀
  -- the whole family of curves
  let ι : Type := Fin r ⊕ (Fin (q + 1) × (Fin g₀ ⊕ Fin g₀)) ⊕ Fin (q + 1)
  let cv : ι → C(Circle, F) :=
    Sum.elim a (Sum.elim (fun p => Sum.elim (α p.1) (β p.1) p.2) dl)
  have hcvsm : ∀ s,
      ContDiff ℝ ∞ fun t : ℝ => (cv s (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) := by
    rintro (i | ⟨i₀, k | k⟩ | i)
    · exact hsm i
    · exact hαsm i₀ k
    · exact hβsm i₀ k
    · have e1 : (fun t : ℝ => (dl i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) = L i :=
        funext (hdl i)
      show ContDiff ℝ ∞ fun t : ℝ => (dl i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))
      rw [e1]
      exact L.contDiff i
  have hgr : ∀ s : ι, ∃ γ : FundamentalGroup F x₀,
      FundamentalGroup.RepresentsLoop γ (cv s) ∧ ∀ i, s = Sum.inl i → γ = g i := by
    rintro (i | s)
    · exact ⟨g i, hrep i, fun i' hi => by rw [Sum.inl.inj hi]⟩
    · obtain ⟨γ, hγ⟩ := FundamentalGroup.exists_representsLoop x₀ (cv (Sum.inr s))
      exact ⟨γ, hγ, fun i hi => by cases hi⟩
  choose gr hgrrep hgrg using hgr
  have hgrg' : ∀ i, gr (Sum.inl i) = g i := fun i => hgrg _ i rfl
  have hper : ∀ c : C(Circle, F), Function.Periodic
      (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) (2 * Real.pi) := by
    intro c t
    show (c (Circle.exp (t + 2 * Real.pi)) : EuclideanSpace ℝ (Fin 3)) = c (Circle.exp t)
    rw [Circle.periodic_exp t]
  obtain ⟨S', hS', u₀, φ, hφ, hφU, κ, Ip, Im, ℓ, hκ, hℓp, hℓm, hann, hΨ, hrel, huniv⟩ :=
    exists_module_pairing (Nat.succ_pos q) h' x₀ cv hcvsm gr hgrrep
  -- the universal property, on the classes of loops
  have huniv' : ∀ (M : Type) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]
      (f : Additive (Abelianization (FundamentalGroup ↥(cutOpen F L.carrier) u₀)) →+ M),
      (∀ x, f (Im x) = (T 1 : ℤ[T;T⁻¹]) • f (Ip x)) →
        ∃! G : Alexander.Module φ hφ →ₗ[ℤ[T;T⁻¹]] M,
          ∀ γ : FundamentalGroup ↥(cutOpen F L.carrier) u₀,
            G (Alexander.Module.mk φ hφ ⟨FundamentalGroup.map
              ⟨Subtype.val, continuous_subtype_val⟩ u₀ γ, hφU γ⟩) =
              f (Additive.ofMul (Abelianization.of γ)) := by
    intro M _ _ f hf
    obtain ⟨G, hG, hGu⟩ := huniv M f hf
    refine ⟨G, fun γ => ?_, fun G' hG' => hGu G' fun y => ?_⟩
    · rw [← hκ]
      exact hG _
    · obtain ⟨γ, rfl⟩ := exists_eq_ofMul_abelianizationOf y
      rw [hκ]
      exact hG' γ
  -- the curve systems generate
  have hgen : ∀ i₀ : Fin (q + 1), AddSubgroup.closure
      (Set.range (fun s : Fin g₀ ⊕ Fin g₀ =>
          Additive.ofMul (Abelianization.of (gr (Sum.inr (Sum.inl (i₀, s)))))) ∪
        (fun k => Additive.ofMul (Abelianization.of (gr (Sum.inr (Sum.inr k))))) '' {i₀}ᶜ) =
        ⊤ := by
    intro i₀
    have h1 := hgenB i₀ x₀ (fun k => gr (Sum.inr (Sum.inl (i₀, Sum.inl k))))
      (fun k => gr (Sum.inr (Sum.inl (i₀, Sum.inr k)))) dl (fun k => gr (Sum.inr (Sum.inr k)))
      (fun k => hgrrep _) (fun k => hgrrep _) hdl (fun k => hgrrep _)
    have h2 := congrArg Subgroup.toAddSubgroup h1
    rw [Subgroup.toAddSubgroup_closure] at h2
    rw [← Subgroup.toAddSubgroup.map_top, ← h2]
    congr 1
    ext y
    constructor
    · rintro (⟨k | k, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact Or.inl (Or.inl ⟨k, rfl⟩)
      · exact Or.inl (Or.inr ⟨k, rfl⟩)
      · exact Or.inr ⟨k, hk, rfl⟩
    · rintro ((⟨k, hk⟩ | ⟨k, hk⟩) | ⟨k, hk, hk'⟩)
      · exact Or.inl ⟨Sum.inl k, congrArg Additive.ofMul hk⟩
      · exact Or.inl ⟨Sum.inr k, congrArg Additive.ofMul hk⟩
      · exact Or.inr ⟨k, hk, congrArg Additive.ofMul hk'⟩
  -- the linking matrix on the curve systems
  have hσ := fun i₀ : Fin (q + 1) => exists_eventually_pushOff_sub_eq_fromBlocks hF hint hedge
    hν hunit ho' (hαsm i₀) (hβsm i₀) (hcross i₀) (hdisj i₀)
  choose σ hσ1 hσ2 using hσ
  have hJ : ∀ i₀, IsUnit (Matrix.fromBlocks 0 (Matrix.diagonal (σ i₀))
      (-Matrix.diagonal (σ i₀)) 0 : Matrix (Fin g₀ ⊕ Fin g₀) (Fin g₀ ⊕ Fin g₀) ℤ).det := by
    intro i₀
    rw [Matrix.det_fromBlocks_zero_diagonal_neg_diagonal_zero (σ i₀)
      (fun k => by rcases hσ1 i₀ k with h | h <;> rw [h] <;> norm_num)]
    exact isUnit_one
  have hJx : ∀ i₀ s s', S' (Sum.inr (Sum.inl (i₀, s))) (Sum.inr (Sum.inl (i₀, s'))) -
      S' (Sum.inr (Sum.inl (i₀, s'))) (Sum.inr (Sum.inl (i₀, s))) =
        (Matrix.fromBlocks 0 (Matrix.diagonal (σ i₀)) (-Matrix.diagonal (σ i₀)) 0 :
          Matrix (Fin g₀ ⊕ Fin g₀) (Fin g₀ ⊕ Fin g₀) ℤ) s s' := by
    intro i₀ s s'
    obtain ⟨ε, hε1, hε2⟩ := (hS'.and (hσ2 i₀)).exists
    rw [hε1, hε1]
    exact hε2 s s'
  have hJd : ∀ (s : Fin g₀ ⊕ Fin g₀) (k : Fin (q + 1)),
      S' (Sum.inr (Sum.inl (Fin.last q, s))) (Sum.inr (Sum.inr k)) =
        S' (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inl (Fin.last q, s))) := by
    intro s k
    have hcomm := eventually_curveLinkingNumber_pushOff_comm hF hint hedge hν hunit ho'
      (hcvsm (Sum.inr (Sum.inl (Fin.last q, s)))) (hcvsm (Sum.inr (Sum.inr k))) (hper _)
      (hper _) (fun t => (cv _ _).2) (fun t => (cv _ _).2) (fun t t' heq => by
        have hmem : (cv (Sum.inr (Sum.inl (Fin.last q, s))) (Circle.exp t) :
            EuclideanSpace ℝ (Fin 3)) ∈ L.carrier := by
          rw [heq]
          show (dl k (Circle.exp t') : EuclideanSpace ℝ (Fin 3)) ∈ L.carrier
          rw [hdl]
          exact Set.mem_iUnion.2 ⟨k, t', rfl⟩
        rcases s with s | s
        · exact hαoff _ _ _ hmem
        · exact hβoff _ _ _ hmem)
    obtain ⟨ε, hε1, hε2⟩ := (hS'.and hcomm).exists
    rw [hε1, hε1]
    exact hε2
  have hSa : ∀ i j, S' (Sum.inl i) (Sum.inl j) = S i j := by
    intro i j
    obtain ⟨ε, hε1, hε2⟩ := (hS'.and hS).exists
    exact (hε1 _ _).trans (hε2 i j).symm
  -- the linking homomorphisms of the components
  have hlam : ∀ (k : Fin (q + 1)) (γ : FundamentalGroup ↥(cutOpen F L.carrier) u₀),
      ℓ (Additive.ofMul (Abelianization.of γ)) (Sum.inr (Sum.inr k)) =
        (L.componentLinkingHom k (u₀ : ↥(L.carrier)ᶜ) (FundamentalGroup.map
          ⟨Subtype.val, continuous_subtype_val⟩ u₀ γ)).toAdd := by
    intro k γ
    obtain ⟨Ψ, hΨ1, hΨ2⟩ := hΨ γ
    rw [← hΨ1]
    exact hΨ2 k (dl k) _ (hdl k) (hgrrep _)
  have key := fun (m : Fin (q + 1) → FundamentalGroup ↥(L.carrier)ᶜ (u₀ : ↥(L.carrier)ᶜ)) =>
    Alexander.duality_of_linking_matrix φ hφ
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ u₀) hφU Ip Im huniv'
      (fun s => Additive.ofMul (Abelianization.of (gr s))) ℓ S' hℓp hℓm
      (fun γ => (hΨ γ).imp fun Ψ hΨ => hΨ.1) (fun k s => Sum.inr (Sum.inl (k, s)))
      (fun k => Sum.inr (Sum.inr k)) hgen
      (fun k => (hann k (dl k) _ (hdl k) (hgrrep _)).symm)
      (fun i₀ => Matrix.fromBlocks 0 (Matrix.diagonal (σ i₀)) (-Matrix.diagonal (σ i₀)) 0)
      hJ hJx hJd (fun k => L.componentLinkingHom k (u₀ : ↥(L.carrier)ᶜ)) hlam m
  refine ⟨u₀, φ, hφ, hφU, κ, Ip, Im, AddMonoidHom.pi fun i =>
      (Pi.evalAddMonoidHom (fun _ : ι => ℤ) (Sum.inl i)).comp ℓ, hκ, fun i j => ?_, fun i j => ?_,
    hrel, huniv, fun μ hμ1 hμ2 => ?_, ?_⟩
  · rw [← hgrg' j]
    exact (hℓp _ _).trans (hSa i j)
  · rw [← hgrg' j]
    exact (hℓm _ _).trans (hSa j i)
  · obtain ⟨hA, -, hB⟩ := key μ hμ1 (fun k k' hk => hμ2 k' k hk.symm)
    refine ⟨hA, fun hncl b hb => ?_⟩
    exact hB hncl Sum.inl b
      (fun i => by rw [hb i, hgrg' i])
  · obtain ⟨μ₀, hμ₀1, hμ₀2⟩ := L.exists_forall_componentLinkingHom_eq (u₀ : ↥(L.carrier)ᶜ)
    obtain ⟨-, ⟨bb, hbb⟩, -⟩ := key μ₀ hμ₀1 (fun k k' hk => hμ₀2 k' k hk.symm)
    refine ⟨g₀, Sum.elim (fun s => cv (Sum.inr (Sum.inl (Fin.last q, s))))
        (fun k => cv (Sum.inr (Sum.inr k.castSucc))),
      Sum.elim (fun s => gr (Sum.inr (Sum.inl (Fin.last q, s))))
        (fun k => gr (Sum.inr (Sum.inr k.castSucc))), bb, ?_, ?_, ?_⟩
    · rintro (s | k)
      exacts [hcvsm (Sum.inr (Sum.inl (Fin.last q, s))), hcvsm (Sum.inr (Sum.inr k.castSucc))]
    · rintro (s | k)
      exacts [hgrrep (Sum.inr (Sum.inl (Fin.last q, s))), hgrrep (Sum.inr (Sum.inr k.castSucc))]
    · rintro (s | k) <;> exact hbb _

/-- **Duality for an oriented surface bounded by a link.**  Let `F` be a compact connected
oriented surface in `ℝ³` with oriented boundary the link `L` of `q + 1` components and positive
unit normal field `ν`; let `U` be the complement of `F` in the complement of `L`.  Let `a i` be
smooth closed curves of `F`, represented by elements `g i` of the fundamental group of `F`, with
linking numbers `S i j = lk (a i, a j⁺)`.  Then there are a point `u₀` of `U`, a surjection `φ`
of the group of `L` at `u₀` onto the integers, an additive map `κ` from the abelianised group of
`U` to the Alexander module of `φ`, push-off homomorphisms `Ip`, `Im` from the abelianised group
of `F` to that of `U` and a homomorphism `ℓ` from the abelianised group of `U` to `ℤ^r` such that

* `ℓ (Ip [g j]) i = S i j` and `ℓ (Im [g j]) i = S j i`;
* `κ (Im x) = T • κ (Ip x)` for every class `x` of `F`, and the Alexander module is universal
  with this property;
* if elements `μ k` of the group of `L`, one for each component, have linking number `±1` with
  their own component and `0` with the others, then `φ (μ k) = ±1` for every `k`; if moreover
  the `μ k` normally generate the group of `L` and the classes `[g i]` form a basis of the
  abelianised group of `F`, then `ℓ` is bijective;
* the abelianised group of `F` has a basis made of the classes of smooth closed curves of
  `F`. -/
theorem exists_module_linking {q : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (q + 1)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) (x₀ : F) {r : ℕ} (a : Fin r → C(Circle, F))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (g : Fin r → FundamentalGroup F x₀)
    (hrep : ∀ i, FundamentalGroup.RepresentsLoop (g i) (a i))
    (S : Matrix (Fin r) (Fin r) ℤ)
    (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
      S i j = curveLinkingNumber (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (IsSeifertMatrix.pushOff ν ε fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))) :
    ∃ (u₀ : ↥(cutOpen F L.carrier))
      (φ : FundamentalGroup ↥(L.carrier)ᶜ (u₀ : ↥(L.carrier)ᶜ) →* Multiplicative ℤ)
      (hφ : Function.Surjective φ)
      (κ : Additive (Abelianization (FundamentalGroup ↥(cutOpen F L.carrier) u₀)) →+
        Alexander.Module φ hφ)
      (Ip Im : Additive (Abelianization (FundamentalGroup F x₀)) →+
        Additive (Abelianization (FundamentalGroup ↥(cutOpen F L.carrier) u₀)))
      (ℓ : Additive (Abelianization (FundamentalGroup ↥(cutOpen F L.carrier) u₀)) →+
        (Fin r → ℤ)),
      (∀ i j, ℓ (Ip (Additive.ofMul (Abelianization.of (g j)))) i = S i j) ∧
      (∀ i j, ℓ (Im (Additive.ofMul (Abelianization.of (g j)))) i = S j i) ∧
      (∀ x, κ (Im x) = (T 1 : ℤ[T;T⁻¹]) • κ (Ip x)) ∧
      (∀ (M : Type) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]
        (f : Additive (Abelianization (FundamentalGroup ↥(cutOpen F L.carrier) u₀)) →+ M),
        (∀ x, f (Im x) = (T 1 : ℤ[T;T⁻¹]) • f (Ip x)) →
          ∃! G : Alexander.Module φ hφ →ₗ[ℤ[T;T⁻¹]] M, ∀ y, G (κ y) = f y) ∧
      (∀ μ : Fin (q + 1) → FundamentalGroup ↥(L.carrier)ᶜ (u₀ : ↥(L.carrier)ᶜ),
        (∀ k, L.componentLinkingHom k (u₀ : ↥(L.carrier)ᶜ) (μ k) = Multiplicative.ofAdd 1 ∨
          L.componentLinkingHom k (u₀ : ↥(L.carrier)ᶜ) (μ k) = Multiplicative.ofAdd (-1)) →
        (∀ i k, i ≠ k → L.componentLinkingHom k (u₀ : ↥(L.carrier)ᶜ) (μ i) = 1) →
          (∀ k, φ (μ k) = Multiplicative.ofAdd 1 ∨ φ (μ k) = Multiplicative.ofAdd (-1)) ∧
          (Subgroup.normalClosure (Set.range μ) = ⊤ →
            ∀ b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))),
              (∀ i, b i = Additive.ofMul (Abelianization.of (g i))) → Function.Bijective ℓ)) ∧
      ∃ (g₀ : ℕ) (c : (Fin g₀ ⊕ Fin g₀) ⊕ Fin q → C(Circle, F))
        (γ : (Fin g₀ ⊕ Fin g₀) ⊕ Fin q → FundamentalGroup F x₀)
        (b : Module.Basis ((Fin g₀ ⊕ Fin g₀) ⊕ Fin q) ℤ
          (Additive (Abelianization (FundamentalGroup F x₀)))),
        (∀ s, ContDiff ℝ ∞ fun t : ℝ => (c s (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
        (∀ s, FundamentalGroup.RepresentsLoop (γ s) (c s)) ∧
        ∀ s, b s = Additive.ofMul (Abelianization.of (γ s)) := by
  obtain ⟨u₀, φ, hφ, -, κ, Ip, Im, ℓ, -, hℓp, hℓm, hrel, huniv, hμ, hb⟩ :=
    h.exists_module_linking_ker x₀ a hsm g hrep S hS
  exact ⟨u₀, φ, hφ, κ, Ip, Im, ℓ, hℓp, hℓm, hrel, huniv, fun μ h1 h2 => ⟨(hμ μ h1 h2).1,
    fun hn => (hμ μ h1 h2).2
      (Abelianization.closure_range_of_eq_top_of_normalClosure_eq_top μ hn)⟩, hb⟩

end Knot.IsSeifertMatrix.IsOrientedSurface

namespace Knot

/-- **The Alexander module of a Seifert matrix.**  Let `A` be a Seifert matrix of a link `L` of
`ℝ³` with at least one component.  There is a base point `u` of the complement of `L` such that,
for all elements `μ k` of the group of `L` at `u`, one for each component, that normally generate
the group and have linking number `±1` with their own component and `0` with the others, there
is a surjection `φ` of the group of `L` onto the integers with `φ (μ k) = ±1` for every `k`,
such that the matrix `T A - Aᵀ` presents the Alexander module of `φ`. -/
theorem IsSeifertMatrix.exists_surjective_isPresentationMatrix {p : ℕ} (hp : 0 < p)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) p} {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : IsSeifertMatrix L A) :
    ∃ u : L.complement, ∀ μ : Fin p → FundamentalGroup L.complement u,
      Subgroup.normalClosure (Set.range μ) = ⊤ →
      (∀ k, L.componentLinkingHom k u (μ k) = ofAdd 1 ∨
        L.componentLinkingHom k u (μ k) = ofAdd (-1)) →
      (∀ i k, i ≠ k → L.componentLinkingHom k u (μ i) = 1) →
      ∃ (φ : FundamentalGroup L.complement u →* Multiplicative ℤ) (hφ : Function.Surjective φ),
        (∀ k, φ (μ k) = ofAdd 1 ∨ φ (μ k) = ofAdd (-1)) ∧
        _root_.Module.IsPresentationMatrix ℤ[T;T⁻¹] (Alexander.Module φ hφ)
          ((T 1 : ℤ[T;T⁻¹]) • A.map C - A.transpose.map C) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hp.ne'
  obtain ⟨F, ν, hsurf, x₀, a, b, hsm, hb, hSev⟩ := hA
  choose γ hγrep hγb using hb
  obtain ⟨u₀, φ, hφ, κ, Ip, Im, ℓ, hℓp, hℓm, hrel, huniv, hμ, -⟩ :=
    hsurf.exists_module_linking x₀ a hsm γ hγrep A hSev
  refine ⟨(u₀ : ↥(L.carrier)ᶜ), fun μ hncl hμ1 hμ2 => ?_⟩
  obtain ⟨hA1, hB⟩ := hμ μ hμ1 hμ2
  exact ⟨φ, hφ, hA1, Alexander.isPresentationMatrix_of_seifert_presentation b κ Ip Im ℓ A
    (fun i j => by rw [hγb j]; exact hℓp i j) (fun i j => by rw [hγb j]; exact hℓm i j)
    (hB hncl b hγb) hrel huniv⟩

/-- **A basis of smooth loops of an oriented surface bounded by a link.**  Let `F` be a compact
connected oriented surface in `ℝ³` with oriented boundary a link `L` of at least one component.
Then there are finitely many closed curves of `F`, smooth as curves of `ℝ³`, whose classes form
a basis of the abelianised fundamental group of `F`. -/
theorem IsSeifertMatrix.IsOrientedSurface.exists_basis_smooth_loops {m : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)} {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) :
    ∃ (r : ℕ) (x₀ : F) (a : Fin r → C(Circle, F))
      (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀)))),
      (∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      ∀ i, ∃ γ : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop γ (a i) ∧
        b i = Additive.ofMul (Abelianization.of γ) := by
  have hx₀ : L 0 0 ∈ F :=
    IsSurfaceWithEdgeAt.mem (h.2.2.1 _ (Set.mem_iUnion.2 ⟨0, 0, rfl⟩))
      (Set.mem_iUnion.2 ⟨0, 0, rfl⟩)
  obtain ⟨u₀, φ, hφ, κ, Ip, Im, ℓ, -, -, -, -, -, g₀, c, γ, bb, hcsm, hcrep, hbb⟩ :=
    h.exists_module_linking (⟨L 0 0, hx₀⟩ : F) (r := 0) (fun i => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) 0 (Filter.Eventually.of_forall fun ε i => i.elim0)
  let e := Fintype.equivFin ((Fin g₀ ⊕ Fin g₀) ⊕ Fin m)
  refine ⟨_, ⟨L 0 0, hx₀⟩, fun i => c (e.symm i), bb.reindex e, fun i => hcsm _, fun i =>
    ⟨γ (e.symm i), hcrep _, ?_⟩⟩
  rw [Module.Basis.reindex_apply]
  exact hbb _

end Knot
