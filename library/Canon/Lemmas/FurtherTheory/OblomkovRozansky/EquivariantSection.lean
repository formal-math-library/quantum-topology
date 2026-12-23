import Canon.Lemmas.OblomkovRozansky.InvariantExactness
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Extending functions from an invariant subspace

If `G` is trivial, the functions on a space are combinations of functions of some weight.  So
functions on a subspace extend to the whole space in a way that commutes with the tori, and for
independent functions of some weight the extensions can be prescribed.

## Main results

* `FurtherTheory.exists_equivariantLift`: the extension.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory

variable {n ℓ : ℕ} {G : Type} [Group G] [Subsingleton G] {R₀ : Subalgebra ℂ (G → ℂ)}
  {Z S : BorelSpace G R₀ n ℓ}

/-- The functions of some weight span all functions. -/
theorem span_hasWeight_eq_top (S : BorelSpace G R₀ n ℓ) :
    Submodule.span ℂ {b : S.ring | ∃ θ, S.HasWeight θ b.1} = ⊤ := by
  let inc : Subalgebra.toSubmodule S.leftInvariants →ₗ[ℂ] S.ring :=
    { toFun := fun u => ⟨u.1, u.2.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hle : (⨆ χ, weightVectors S.invariantTranslate χ) ≤
      (Submodule.span ℂ {b : S.ring | ∃ θ, S.HasWeight θ b.1}).comap inc :=
    iSup_le fun χ u hu => Submodule.subset_span ⟨χ.toHomUnits⁻¹.comp (MonoidHom.snd G _),
      (hasWeight_iff (fun _ => map_one χ.toHomUnits⁻¹) u).2 (by
        convert hu using 1
        refine congrArg _ (MonoidHom.ext fun s => ?_)
        show ((((χ.toHomUnits s)⁻¹)⁻¹ : ℂˣ) : ℂ) = χ s
        rw [inv_inv]
        rfl)⟩
  rw [iSup_weightVectors_invariantTranslate] at hle
  refine eq_top_iff.2 fun a _ => ?_
  exact hle (Submodule.mem_top (x := ⟨a.1, mem_leftInvariants.2 ⟨a.2, fun g z => by
    rw [Subsingleton.elim g 1]
    exact congrArg a.1 (one_smul _ z)⟩⟩))

/-- Functions on a subspace extend to the whole space by a linear map that commutes with the tori,
and it can be prescribed on independent functions of some weight. -/
theorem exists_equivariantLift (i : Z.Point → S.Point)
    (hi : ∀ a ∈ S.ring, (fun z => a (i z)) ∈ Z.ring)
    (hi' : ∀ a ∈ Z.ring, ∃ b ∈ S.ring, ∀ z, b (i z) = a z)
    (hsmul : ∀ (s : StrongGroup G n ℓ) z, i (strongIncl G n ℓ s • z) = strongIncl G n ℓ s • i z)
    {κ : Type*} (f : κ → S.ring) (hf : ∀ k, ∃ θ, S.HasWeight θ (f k).1)
    (hind : LinearIndependent ℂ fun k => (⟨_, hi _ (f k).2⟩ : Z.ring)) :
    ∃ lift : Z.ring →ₗ[ℂ] S.ring, (∀ (s : StrongGroup G n ℓ) (a b : Z.ring),
      (∀ z, b.1 z = a.1 (strongIncl G n ℓ s • z)) →
        ∀ z, (lift b).1 z = (lift a).1 (strongIncl G n ℓ s • z)) ∧
      (∀ a z, (lift a).1 (i z) = a.1 z) ∧ ∀ k, lift ⟨_, hi _ (f k).2⟩ = f k := by
  let res : S.ring →ₗ[ℂ] Z.ring :=
    { toFun := fun a => ⟨_, hi _ a.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let t : Set Z.ring := res '' {b : S.ring | ∃ θ, S.HasWeight θ b.1}
  have ht : Submodule.span ℂ t = ⊤ := by
    rw [Submodule.span_image, span_hasWeight_eq_top, Submodule.map_top, LinearMap.range_eq_top]
    exact fun a => let ⟨b, hb, e⟩ := hi' a.1 a.2; ⟨⟨b, hb⟩, Subtype.ext (funext e)⟩
  obtain ⟨s, hst, hs, hts, hind'⟩ := exists_linearIndepOn_id_extension
    (s := Set.range fun k => res (f k)) (t := t) hind.linearIndepOn_id
      (by rintro _ ⟨k, rfl⟩; exact ⟨_, hf k, rfl⟩)
  let B : Module.Basis s ℂ Z.ring := Module.Basis.mk hind' (by
    rw [← ht, Submodule.span_le]
    simpa using hts)
  have hB : ∀ x, B x = x.1 := fun x => Module.Basis.mk_apply _ _ _
  have hg : ∀ x : s, ∃ (b : S.ring) (θ : StrongGroup G n ℓ →* ℂˣ), S.HasWeight θ b.1 ∧
      res b = x.1 ∧ ∀ k, res (f k) = x.1 → b = f k := fun x => by
    by_cases h : ∃ k, res (f k) = x.1
    · obtain ⟨k, hk⟩ := h
      obtain ⟨θ, hθ⟩ := hf k
      exact ⟨f k, θ, hθ, hk, fun k' hk' => congrArg f (hind.injective (hk.trans hk'.symm))⟩
    · obtain ⟨b, ⟨θ, hθ⟩, e⟩ := hst x.2
      exact ⟨b, θ, hθ, e, fun k hk => absurd ⟨k, hk⟩ h⟩
  choose g θ hθ hres hfix using hg
  have hg' : ∀ x, B.constr ℂ g (B x) = g x := fun x => B.constr_basis ℂ g x
  refine ⟨B.constr ℂ g, fun σ a b hab z => ?_, fun a z => ?_, fun k => ?_⟩
  · let D : Z.ring →ₗ[ℂ] Z.ring := B.constr ℂ fun x => (θ x σ : ℂ) • B x
    have h₁ : ∀ a z, (D a).1 z = a.1 (strongIncl G n ℓ σ • z) := fun a z =>
      LinearMap.congr_fun (f := (LinearMap.proj z).comp (Z.ring.val.toLinearMap.comp D))
        (g := (LinearMap.proj (strongIncl G n ℓ σ • z)).comp Z.ring.val.toLinearMap)
        (B.ext fun x => by
          show (D (B x)).1 z = (B x).1 (strongIncl G n ℓ σ • z)
          rw [B.constr_basis, hB, ← hres x]
          show (θ x σ : ℂ) * (g x).1 (i z) = (g x).1 (i (strongIncl G n ℓ σ • z))
          rw [hsmul, hθ]) a
    have h₂ : ∀ a, (B.constr ℂ g (D a)).1 z = (B.constr ℂ g a).1 (strongIncl G n ℓ σ • z) :=
      LinearMap.congr_fun
        (f := (LinearMap.proj z).comp (S.ring.val.toLinearMap.comp ((B.constr ℂ g).comp D)))
        (g := (LinearMap.proj (strongIncl G n ℓ σ • z)).comp
          (S.ring.val.toLinearMap.comp (B.constr ℂ g)))
        (B.ext fun x => by
          show (B.constr ℂ g (D (B x))).1 z = (B.constr ℂ g (B x)).1 (strongIncl G n ℓ σ • z)
          rw [B.constr_basis, map_smul, hg', hθ]
          rfl)
    rw [show b = D a from Subtype.ext (funext fun z => (hab z).trans (h₁ a z).symm), h₂]
  · exact LinearMap.congr_fun
      (f := (LinearMap.proj (i z)).comp (S.ring.val.toLinearMap.comp (B.constr ℂ g)))
      (g := (LinearMap.proj z).comp Z.ring.val.toLinearMap)
      (B.ext fun x => by
        show (B.constr ℂ g (B x)).1 (i z) = (B x).1 z
        rw [hg', hB, ← hres x]
        rfl) a
  · have h := hg' ⟨res (f k), hs ⟨k, rfl⟩⟩
    rw [hB] at h
    exact h.trans (hfix _ k rfl)

end FurtherTheory
