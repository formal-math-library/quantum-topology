import Canon.Lemmas.GeometricCanonicalBasis.AffineBundleSmooth
import Canon.Lemmas.GeometricCanonicalBasis.FlagIrreducible
import Canon.Lemmas.GeometricCanonicalBasis.Sink.Pieces
import Canon.Lemmas.GeometricCanonicalBasis.Sink.Position

/-!
# Induction over the strata at a sink

Let `i` be a sink of a graph, and let `w` be a type of flags. The scheme of flags of type `w` over
the representations whose image at `i` has codimension at most `n` consists of the part over those
of codimension less than `n` and of pieces that are bundles of affine spaces over schemes of flags
that begin with `n i`. So a property of morphisms to the space of representations can be shown by
induction over `n`.

## Main results

* `prop_of_sink_pieces`: this induction.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} [Finite I] [Finite Ω] {out inn : Ω → I} {k : Type u} [Field k] {d : I → ℕ}

omit [Finite Ω] in
/-- A bundle of affine spaces over an open subset of a scheme of flags is irreducible or empty. -/
theorem preirreducibleSpace_of_isAffineBundle [Infinite k] {m : ℕ} {v : Fin m → I → ℕ}
    {U : (flagScheme out inn k d v).Opens} {X : Scheme.{u}} {g : X ⟶ U.toScheme} {e : ℕ}
    (hg : IsAffineBundle g e) : PreirreducibleSpace X := by
  obtain hX | ⟨⟨x⟩⟩ := isEmpty_or_nonempty X
  · exact ⟨fun _ _ _ _ ⟨x, _⟩ ↦ (hX.false x).elim⟩
  · have := irreducibleSpace_flagScheme out inn k
      ((nonempty_flagScheme_iff out inn k d v).1 ⟨U.ι (g x)⟩)
    have : Nonempty U := ⟨g x⟩
    have : IrreducibleSpace U := U.ι.isOpenEmbedding.irreducibleSpace
    exact hg.irreducibleSpace.toPreirreducibleSpace

/-- Induction over the strata at a sink. -/
theorem prop_of_sink_pieces [Infinite k] {S : ∀ ⦃X : Scheme.{u}⦄, (X ⟶ repSpace out inn k d) → Prop}
    (h₁ : ∀ {m : ℕ} {v : Fin m → I → ℕ} (V : (flagScheme out inn k d v).Opens) ⦃Z U : Scheme.{u}⦄
      (c : Z ⟶ V) (j : U ⟶ V), IsClosedImmersion c → IsOpenImmersion j →
      IsCompl (Set.range c) (Set.range j) →
      Smooth (c ≫ V.ι ≫ flagMap out inn k d v ≫ repSpace out inn k d ↘ Spec (.of k)) →
      PreirreducibleSpace Z → S (c ≫ V.ι ≫ flagMap out inn k d v) →
      S (j ≫ V.ι ≫ flagMap out inn k d v) → S (V.ι ≫ flagMap out inn k d v))
    (h₂ : ∀ {m : ℕ} {v : Fin m → I → ℕ} (V : (flagScheme out inn k d v).Opens) ⦃X : Scheme.{u}⦄
      (g : X ⟶ V) (e : ℕ), IsAffineBundle g e → S (V.ι ≫ flagMap out inn k d v) →
      S (g ≫ V.ι ≫ flagMap out inn k d v))
    {i : I} (hi : ∀ h, out h ≠ i) {m : ℕ} {w : Fin m → I → ℕ} {n : ℕ}
    (h : ∀ a : Fin m → ℕ, ∑ r, a r = n → (∀ r, a r ≤ w r i) →
      S ((flagMap out inn k d (sinkType i a w) ⁻¹ᵁ (sinkLocus out inn k d i (n + 1)).compl).ι ≫
        flagMap out inn k d (sinkType i a w)))
    (h' : S ((flagMap out inn k d w ⁻¹ᵁ (sinkLocus out inn k d i n).compl).ι ≫
      flagMap out inn k d w)) :
    S ((flagMap out inn k d w ⁻¹ᵁ (sinkLocus out inn k d i (n + 1)).compl).ι ≫
      flagMap out inn k d w) := by
  obtain ⟨N, C, u, a, g, -, hu, hg, hgu, ha, ha', hdisj, hunion, hclosed⟩ :=
    exists_sink_pieces (inn := inn) (k := k) (d := d) (w := w) hi n
  have hsmooth {m : ℕ} (w : Fin m → I → ℕ) :
      Smooth (flagMap out inn k d w ≫ repSpace out inn k d ↘ Spec (.of k)) :=
    have := smoothOfRelativeDimension_flagScheme out inn k d w
    SmoothOfRelativeDimension.smooth (Nat.card (ChartIndex out inn w)) _
  refine opens_induction_of_pieces u
    (B := flagMap out inn k d w ⁻¹' sinkLocus out inn k d i (n + 1)) hclosed (fun j ↦ ?_) hdisj
    (P := fun V ↦ S (V.ι ≫ flagMap out inn k d w)) ?_ _
    (flagMap out inn k d w ⁻¹ᵁ (sinkLocus out inn k d i n).compl) rfl ?_ h'
  · refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
    have : x ∈ ⋃ j, Set.range (u j) := Set.mem_iUnion.2 ⟨j, hx'⟩
    rw [hunion] at this
    exact this.2 hx
  · intro V V' hV j c hc hcV hcompl hV'
    obtain ⟨e, he⟩ := hg j
    have h₃ : c ≫ V.ι ≫ flagMap out inn k d w =
        g j ≫ (flagMap out inn k d (sinkType i (a j) w) ⁻¹ᵁ
          (sinkLocus out inn k d i (n + 1)).compl).ι ≫
            flagMap out inn k d (sinkType i (a j) w) := by
      rw [hgu, ← hcV, Category.assoc]
    refine h₁ V c (Scheme.homOfLE _ hV) hc inferInstance hcompl ?_
      (preirreducibleSpace_of_isAffineBundle he) ?_ ?_
    · have := hsmooth (sinkType i (a j) w)
      have := he.smooth
      rw [← Category.assoc, ← Category.assoc, Category.assoc c, h₃, Category.assoc, Category.assoc]
      infer_instance
    · rw [h₃]
      exact h₂ _ _ e he (h (a j) (ha j) (ha' j))
    · rwa [Scheme.homOfLE_ι_assoc]
  · rw [hunion]
    refine congrArg (fun Z : Set (flagScheme out inn k d w) ↦ Zᶜ) (a₁ :=
      flagMap out inn k d w ⁻¹' sinkLocus out inn k d i n) (Set.ext fun x ↦ ?_)
    have := sinkLocus_antitone (inn := inn) (k := k) (d := d) hi n.le_succ
    refine ⟨fun hx ↦ ?_, ?_⟩
    · by_cases hx' : flagMap out inn k d w x ∈ sinkLocus out inn k d i (n + 1)
      exacts [.inl hx', .inr ⟨hx, hx'⟩]
    · rintro (hx | hx)
      exacts [this hx, hx.1]

end ComparisonTheorems.GeometricCanonicalBasis
