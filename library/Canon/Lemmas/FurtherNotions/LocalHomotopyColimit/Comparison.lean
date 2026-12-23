/-
The homotopy colimit and the chains on all blob diagrams.
-/
import Canon.Lemmas.FurtherNotions.HomotopyColimit.Invariance
import Canon.Lemmas.FurtherNotions.LocalHomotopyColimit.Projection

/-!
# The homotopy colimit and chains on blob diagrams

The homotopy colimit of a diagram on the nonempty finite sets of cuts is quasi-isomorphic to the
complex of chains on blob diagrams.

## Main results

* `FurtherNotions.LocalHocolim.quasiIso_projection`: the complexes of chains with given cuts outside the
  blobs have the same homotopy colimit as the diagram.
-/

open CategoryTheory ChainFactorization FurtherProofs.BlobGluing FurtherNotions.HomotopyColimit

universe w

noncomputable section

namespace FurtherNotions.LocalHocolim

variable {C : Type} [LinearOrder C] {K : Type w} [CommRing K]
  (F : (Cuts C)ᵒᵈ ⥤ ChainComplex (ModuleCat.{w} K) ℕ)

variable {F} in
theorem exactAt_kernelPart {S : Finset C} (hS : S.Nonempty) (n : ℕ) :
    (kernelPart F S).complex.ExactAt n := by
  rw [exactAt_iff]
  intro z hz
  obtain ⟨h1, h2⟩ := (kernelPart F S).val_mem z
  have hd : diff F ((kernelPart F S).val n z) = 0 := by
    cases n with
    | zero => exact diff_eq_zero h1
    | succ n => exact ((kernelPart F S).val_d z).symm.trans ((congrArg _ hz).trans (map_zero _))
  obtain ⟨w, hw, hw0, hwd⟩ := exists_diff_eq hS h1 hd
  obtain ⟨w', hw'⟩ := (kernelPart F S).exists_val_eq (n := n + 1) (v := w)
    ⟨hw, LinearMap.mem_ker.2 ((congrArg (glue _) hw0).trans (map_zero _))⟩
  have h3 : glue (S : Set C)ᶜ ((kernelPart F S).val n z ∅) = 0 := LinearMap.mem_ker.1 h2
  refine ⟨w', (kernelPart F S).val_injective n (((kernelPart F S).val_d w').trans ?_)⟩
  rw [hw', hwd, h3, Finsupp.single_zero, sub_zero]

theorem projectionAt_surjective (S : Cuts C) (n : ℕ) :
    Function.Surjective ((projectionAt F S).f n) := fun a => by
  have h0 : (DFinsupp.single (S, n) a : Total F) ∈ coefficients F S.1 n ∅ :=
    mem_coefficients.2 ⟨single_mem_supportedOn (i := (S, n)) ⟨rfl, subset_rfl, by simp⟩ a, by simp⟩
  have h : Finsupp.single ∅ (DFinsupp.single (S, n) a : Total F) ∈ localChains F S.1 n :=
    single_mem_chainsOn ⟨by simp, by simp⟩ h0
  obtain ⟨v, hv⟩ := (localPart F S.1).exists_val_eq h
  refine ⟨v, ?_⟩
  change atEmpty F S.1 ((localPart F S.1).val n v) (S, n) = a
  have h1 : glue (S.1 : Set C)ᶜ (DFinsupp.single (S, n) a : Total F) = DFinsupp.single (S, n) a :=
    glue_eq_self (single_mem_supportedOn (i := (S, n)) (fun _ h => not_not.2 h) a)
  rw [hv, atEmpty, LinearMap.comp_apply, Finsupp.lapply_apply, Finsupp.single_eq_same, h1,
    DFinsupp.single_eq_same]

theorem projectionAt_eq_zero_iff (S : Cuts C) (n : ℕ) (v : (localPart F S.1).complex.X n) :
    (projectionAt F S).f n v = 0 ↔
      ∃ b, (Subcomplex.incl (L := kernelPart F S.1) (L' := localPart F S.1)
        fun _ => inf_le_left).f n b = v := by
  have h : (projectionAt F S).f n v = atEmpty F S.1 ((localPart F S.1).val n v) (S, n) := rfl
  rw [h]
  constructor
  · intro h0
    obtain ⟨b, hb⟩ := (kernelPart F S.1).exists_val_eq (n := n) (v := (localPart F S.1).val n v)
      ⟨(localPart F S.1).val_mem v, LinearMap.mem_ker.2 (DFinsupp.ext fun i => by
        by_contra hi
        obtain ⟨h1, h2⟩ := atEmpty_mem ((localPart F S.1).val_mem v) i hi
        exact hi (by rw [← show (S, n) = i from Prod.ext (Subtype.ext h1.symm) h2.symm, h0]; rfl))⟩
    exact ⟨b, (localPart F S.1).val_injective n hb⟩
  · rintro ⟨b, rfl⟩
    exact congrArg (fun w : Total F => w (S, n))
      (LinearMap.mem_ker.1 ((kernelPart F S.1).val_mem b).2)

/-- The chains with given cuts outside the blobs have the homotopy colimit of `F`. -/
theorem quasiIso_projection : QuasiIso (objectMap (projection F)) :=
  quasiIso_objectMap (kernelInclusion F) (projection F)
    (fun S n _ _ h => (kernelPart F S.ofDual.1).val_injective n
      (congrArg ((localPart F S.ofDual.1).val n) h))
    (fun S n => projectionAt_surjective F S.ofDual n)
    (fun S n v => projectionAt_eq_zero_iff F S.ofDual n v)
    fun S n => exactAt_kernelPart S.ofDual.2 n

end FurtherNotions.LocalHocolim

end
