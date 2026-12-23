/-
One push makes a graded submanifold transverse to finitely many others.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Exists
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Data
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.RegularForall
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.TransverseForall

/-!
# A graded submanifold and finitely many others

One isotopy makes a graded submanifold of the fibre over the symmetric points transverse to finitely
many others, and then one path of structures is regular for all pairs.

## Main results

* `SeidelSmith.GradedSubmanifold.exists_carries_transverse`
* `SeidelSmith.GradedSubmanifold.exists_isSpherePair_forall`
-/

open Set Function EmbeddedKahler SymplecticKhovanov Braid HeegaardFloer
open FurtherTheory.SymplecticKhovanov FurtherProofs.SeidelSmith
open scoped ContDiff Manifold

noncomputable section

namespace SeidelSmith

variable {m : ℕ}

/-- **One isotopy makes a graded submanifold transverse to finitely many others.** -/
theorem GradedSubmanifold.exists_carries_transverse {I : Type*} [Finite I] (hm : 1 ≤ m)
    (T : GradedSubmanifold m) (X : I → GradedSubmanifold m) :
    ∃ T' : GradedSubmanifold m, Carries 1 T T' ∧ ∀ i, ∀ y ∈ T'.carrier ∩ (X i).carrier,
      tangent T'.carrier y ⊓ tangent (X i).carrier y = ⊥ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have ht := strictMono_symmetricPoints m
  have hμ : Injective fun k => (symmetricPoints m k : ℂ) :=
    Complex.ofReal_injective.comp ht.injective
  have hY := isRegularFibre_fibre hm hμ
  have hT := T.isExactPath
  obtain ⟨H, Φ, hΦ, -, -, -, h⟩ := exists_transverse_isotopy_forall hY (finrank_slice_eq_add m)
    hT.isSubmanifold hT.isCompact (hT.mapsTo 0 h0) (fun i => (X i).isExactPath.isSubmanifold)
    fun i => (X i).isExactPath.isCompact
  obtain ⟨k, hk, hθ⟩ := hT.exists_primitive
  obtain ⟨f, hf, hfT⟩ := hY.exists_isExactPath hT.isCompact hT.isSubmanifold hk hθ
    ⟨hT.mapsTo 0 h0, _, _, hΦ, rfl⟩
  obtain ⟨a', ha'⟩ := areJoined_image_of_isExactPath hm (c := fun _ k => (symmetricPoints m k : ℂ))
    (fun _ _ => hμ) hf T.isGrading
  have hf1 := hf.member h1
  rw [← hfT] at h
  have hγ := isBraidLoop_one ht (sum_symmetricPoints m)
  obtain ⟨p, hp⟩ := exists_hasTrace_loop hγ.1 (isConfigurationOf_real ht)
  exact ⟨⟨f 1 '' T.carrier, a', hf1, ha'.isGrading_right,
    isSpherePower_of_areJoined ha' T.isSpherePower⟩,
    ⟨_, _, p, hγ, hp, _, p, hγ.1.1, hp, .refl p, ha'⟩, h⟩

/-- **One manifold with one path of structures is regular for finitely many pairs.** -/
theorem GradedSubmanifold.exists_isSpherePair_forall {I : Type*} [Finite I] (hm : 1 ≤ m)
    {T : GradedSubmanifold m} {X : I → GradedSubmanifold m}
    (ht : ∀ i, ∀ y ∈ T.carrier ∩ (X i).carrier,
      tangent T.carrier y ⊓ tangent (X i).carrier y = ⊥) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (Fin (2 * m) → ℂ) M)
      (_ : IsManifold 𝓘(ℝ, Fin (2 * m) → ℂ) ∞ M) (_ : IsManifold 𝓘(ℂ, Fin (2 * m) → ℂ) ω M)
      (ι : M → Slice m) (J : EndomorphismPath 𝓘(ℝ, Fin (2 * m) → ℂ) M) (deg : I → M → ℤ),
      range ι = fibre m (fun k => (symmetricPoints m k : ℂ)) ∧ ∀ i, IsSpherePair m (fibreVolume m)
        T.carrier T.grading (X i).carrier (X i).grading ι J (deg i) := by
  have hμ : Injective fun k => (symmetricPoints m k : ℂ) :=
    Complex.ofReal_injective.comp (strictMono_symmetricPoints m).injective
  obtain ⟨M, i1, i2, i3, i4, ι, hι, hr⟩ := exists_isKahlerEmbedding_fibre hm hμ
  have hη := isVolumeFormOn_fibre hm hμ
  have gr (X : GradedSubmanifold m) :
      IsGradedLagrangian (range ι) (fibreVolume m) X.carrier X.grading := hr ▸ X.isGradedLagrangian
  obtain ⟨J, hJ, hJr⟩ := exists_isFloerPath_isRegularFor hι (gr T) T.isExactPath.isCompact
    (fun i => gr (X i)) (fun i => (X i).isExactPath.isCompact) ht
  choose deg hdeg using fun i => exists_maslovDegree hι (gr T) (gr (X i)) (ht i)
  obtain ⟨K, hK, hJK⟩ := exists_eq_complexStructure hJ
  exact ⟨M, i1, i2, i4, i3, ι, J, deg, hr, fun i => ⟨⟨hι, rfl, ⟨K, hK, hJ.1, fun s hs p v =>
    (hJ.2.1 s hs p v v).2, hJK⟩, ht i, hJr i, fun x h₀ h₁ => hdeg i x ⟨h₀, h₁⟩⟩, rfl, hr ▸ hη, gr T,
      gr (X i), T.isSpherePower, (X i).isSpherePower⟩⟩

end SeidelSmith
