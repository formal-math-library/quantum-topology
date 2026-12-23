/-
The splitting of the link-homotopy group, from the class of the last string.
-/
import Canon.Lemmas.LinkHomotopy.Colouring.Detect
import Canon.Lemmas.LinkHomotopy.Insertion.Section
import Canon.Lemmas.LinkHomotopy.KernelSurjective
import Canon.Lemmas.LinkHomotopy.Plane.Motion
import Canon.Lemmas.LinkHomotopy.Splitting.Semidirect

/-!
# The kernel of deleting the last string and the splitting

If the homomorphism of the classes of the last string kills the relators of the reduced free
group, then it identifies the reduced free group with the kernel of deleting the last string: it
is onto by the extension lemma and one-to-one as the reduced class is invariant under link
homotopy.  With straight insertion this gives the semidirect decomposition.

## Main results

* `LinkHomotopy.exists_kernelIso`: the kernel is the reduced free group.
* `LinkHomotopy.exists_splitting`: the group is the semidirect product.
-/

open Set Function
open scoped unitInterval
open DiscStringLink (openDisc puncturedDisc IsArcSystem IsMeridianHom IsLastStringClass
  IsEscapeArc HomotopyClass)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ} {p : Fin (n + 1) ↪ openDisc}
  {b : puncturedDisc fun j : Fin n => (p j.castSucc : ℂ)} {a : Fin n → C(I, ℂ)}

/-- The kernel of deleting the last string is the reduced free group, by the class of the last
string. -/
theorem exists_kernelIso (hb : (b : ℂ) = p (Fin.last n))
    (ha : IsArcSystem (fun j : Fin n => (p j.castSucc : ℂ)) b a)
    {e : FreeGroup (Fin n) →* (FundamentalGroup _ b)ᵐᵒᵖ} (he : IsMeridianHom a e)
    (hrel : ∀ L L' : DiscStringLink p, (∀ j : Fin n, L.IsStraight j.castSucc) →
      (∀ j : Fin n, L'.IsStraight j.castSucc) → ∀ w w' : FreeGroup (Fin n),
      IsLastStringClass L (e w) → IsLastStringClass L' (e w') →
      ReducedFreeGroup.mk _ w = ReducedFreeGroup.mk _ w' →
        HomotopyClass.mk L = HomotopyClass.mk L') :
    ∃ Φ : MonoidHom.mker (HomotopyClass.sublinkHom (p := p) (Fin.last n).succAboveEmb) ≃*
        ReducedFreeGroup (Fin n),
      ∀ (L : DiscStringLink p) (w : FreeGroup (Fin n)) h, (∀ j : Fin n, L.IsStraight j.castSucc) →
        IsLastStringClass L (e w) → Φ ⟨.mk L, h⟩ = ReducedFreeGroup.mk _ w := by
  obtain ⟨Θ, hΘ0, hΘ, hrep⟩ := exists_kernelHom hb
  have hbij := Plane.bijective_of_isMeridianHom ha he
  let f : FreeGroup (Fin n) →* MonoidHom.mker
      (HomotopyClass.sublinkHom (p := p) (Fin.last n).succAboveEmb) :=
    (Θ.comp e).codRestrict _ fun w => hΘ0 _
  have hf : ∀ (L : DiscStringLink p) w, (∀ j : Fin n, L.IsStraight j.castSucc) →
      IsLastStringClass L (e w) → (f w : HomotopyClass p) = .mk L := fun L w hL h => hΘ L _ hL h
  have hnormal : Subgroup.normalClosure (FreeGroup.reducedRelators (Fin n)) ≤ f.toHomUnits.ker :=
    fun w hw => by
      obtain ⟨L, hL, hc, -⟩ := hrep (e w)
      obtain ⟨L₁, hL₁, hc₁, -⟩ := hrep (e 1)
      refine MonoidHom.mem_ker.2 (Units.ext (Subtype.ext ?_))
      rw [f.coe_toHomUnits]
      refine (hf L w hL hc).trans ((hrel L L₁ hL hL₁ w 1 hc hc₁ ?_).trans ?_)
      · rw [map_one]
        exact (QuotientGroup.eq_one_iff w).2 hw
      · rw [← hf L₁ 1 hL₁ hc₁, map_one]
        rfl
  let g : ReducedFreeGroup (Fin n) →*
      MonoidHom.mker (HomotopyClass.sublinkHom (p := p) (Fin.last n).succAboveEmb) :=
    (Units.coeHom _).comp (QuotientGroup.lift _ f.toHomUnits hnormal)
  have hg : ∀ w, g (ReducedFreeGroup.mk _ w) = f w := fun w => rfl
  have hgbij : Bijective g := by
    refine ⟨fun x y hxy => ?_, fun ⟨x, hx⟩ => ?_⟩
    · obtain ⟨w, rfl⟩ := ReducedFreeGroup.exists_mk_eq x
      obtain ⟨w', rfl⟩ := ReducedFreeGroup.exists_mk_eq y
      obtain ⟨L, hL, hc, -⟩ := hrep (e w)
      obtain ⟨L', hL', hc', -⟩ := hrep (e w')
      refine mk_eq_of_linkHomotopic ha he hL hL' hc hc' ?_
      rw [← hf L w hL hc, ← hf L' w' hL' hc', ← hg, ← hg, hxy]
    · obtain ⟨L, hL, rfl⟩ := exists_isStraight_mk_eq hx
      obtain ⟨c, hc, -⟩ := existsUnique_isLastStringClass (b := b) hb hL
      obtain ⟨w, rfl⟩ := hbij.2 c
      exact ⟨ReducedFreeGroup.mk _ w, Subtype.ext ((congrArg _ (hg w)).trans (hf L w hL hc))⟩
  refine ⟨(MulEquiv.ofBijective g hgbij).symm, fun L w h hL hc => ?_⟩
  rw [MulEquiv.symm_apply_eq]
  exact Subtype.ext ((hf L w hL hc).symm.trans (congrArg Subtype.val (hg w).symm))

/-- Given the kernel isomorphism and the section, the group is the semidirect product. -/
theorem exists_splitting {Q : Type} [Monoid Q] {δ : HomotopyClass p →* Q}
    (s : Q →* HomotopyClass p) (hs : ∀ τ, δ (s τ) = τ)
    (Φ : MonoidHom.mker δ ≃* ReducedFreeGroup (Fin n)) :
    ∃ (φ : Qˣ →* MulAut (ReducedFreeGroup (Fin n)))
      (Ψ : SemidirectProduct (ReducedFreeGroup (Fin n)) Qˣ φ ≃* HomotopyClass p),
      (∀ w, Ψ (.inl w) = (Φ.symm w).1) ∧ ∀ τ, Ψ (.inr τ) = s τ := by
  obtain ⟨φ, Ψ, h1, h2⟩ := exists_semidirect isUnit_homotopyClass δ s hs
    ((MonoidHom.mker δ).subtype.comp Φ.symm.toMonoidHom)
    (Subtype.val_injective.comp Φ.symm.injective) fun x =>
      ⟨fun hx => ⟨Φ ⟨x, hx⟩, by simp⟩, by rintro ⟨w, rfl⟩; exact (Φ.symm w).2⟩
  exact ⟨φ, Ψ, h1, h2⟩

end LinkHomotopy

end
