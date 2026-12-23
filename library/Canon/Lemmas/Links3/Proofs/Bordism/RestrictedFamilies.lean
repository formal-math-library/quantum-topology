import Canon.Lemmas.Links3.Proofs.Bordism.ContinuousBordisms
import Canon.Lemmas.Links3.Proofs.Bordism.ContinuousIntervals
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GammaSegal
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.NormalGrid
import Canon.Published3.SegalSpace.GammaObject

/-!
# Restricted families of bordisms

The proofs pull a continuous family of bordisms back along any continuous map of simplices and cut
it to any finer grid of intervals.  Over every point of the simplex the family is a vertex of the
official `Γ`-object of bordisms.  The restricted family has there the smaller intervals, and the
parts over their box of the total spaces over the image point.  The components of the families are
the entries of the tuples of bordisms.

## Main results

* `restrictOfDim_eq_iff`, `restrict_eq_iff`: the restricted family, in terms of the vertices of the
  `Γ`-object of bordisms.
* `comap_eq_iff`: a grid pulled back along a continuous map of simplices, in terms of the vertices
  of the space of intervals.
* `restrict_entry`: the entries of a tuple of bordisms restrict to the components of the family.
-/

open CategoryTheory Opposite Set HigherBord Canon.Bordism
open Published3.Links.ContinuousBordisms Published3.Links.ContinuousIntervals
open scoped Simplicial

namespace Published3.Links.RestrictedFamilies

variable {n d l l' : ℕ} {m : HigherCat.SegalGamma}

section OfDim

variable {K K' : (Fin d → SimplexCategory)ᵒᵖ}

/-- Over every point a continuous family of bordisms is a vertex of the official `Γ`-object of
bordisms. -/
theorem exists_sameMember (σ : BordismFamilyOfDim n d m (fun i => (K.unop i).len) l)
    (s : Canon.TopologicalSimplex l) (s₀ : Canon.TopologicalSimplex 0) :
    ∃ p : (((PBordGamma n d).obj m).obj K).obj (op ⦋0⦌),
      σ.SameMember s (StablePBordTuple.toOfDim p) s₀ := by
  obtain ⟨p, hp⟩ := toOfDim_bijective.2 (σ.restrict (ContinuousMap.const _ s)
    (σ.intervals.comap (ContinuousMap.const _ s)) (σ.intervals.refines_comap _))
  refine ⟨p, hp ▸ ⟨fun _ _ => ⟨rfl, rfl⟩, fun e β => ⟨fun he => ⟨?_, he⟩, fun he => he.2⟩⟩⟩
  exact (σ.isBordismFamily β).mem_box _ he

/-- A point of the total space of a vertex, as a point of the continuous family over a point. -/
theorem mem_total_iff {p : (((PBordGamma n d).obj m).obj K).obj (op ⦋0⦌)}
    (s₀ : Canon.TopologicalSimplex 0) {β : Fin m} {x : TotalInf d 0} :
    x ∈ PBordGamma.total p β ↔ ((x.1, x.2.1), s₀) ∈ (StablePBordTuple.toOfDim p).part β := by
  rw [show x = (x.1, x.2.1, stdToExt s₀) from
    Prod.ext rfl (Prod.ext rfl (extSimplex_zero_eq _ _))]
  rfl

/-- **Restriction of a family of bordisms.**  A continuous family of bordisms, pulled back along a
continuous map of simplices and cut to a finer grid, is the family with that grid whose vertex of
the official `Γ`-object of bordisms over every point is the part of the vertex over the image point
that lies over the box of its intervals. -/
theorem restrictOfDim_eq_iff
    (σ : BordismFamilyOfDim n d m (fun i => (K.unop i).len) l)
    (c : C(Canon.TopologicalSimplex l', Canon.TopologicalSimplex l))
    (J : IntervalGrid (fun i => (K'.unop i).len) l') (h : J.Refines σ.intervals c)
    (τ : BordismFamilyOfDim n d m (fun i => (K'.unop i).len) l') :
    σ.restrict c J h = τ ↔ τ.intervals = J ∧ ∀ s s₀,
      ∀ p : (((PBordGamma n d).obj m).obj K).obj (op ⦋0⦌),
      ∀ q : (((PBordGamma n d).obj m).obj K').obj (op ⦋0⦌),
        σ.SameMember (c s) (StablePBordTuple.toOfDim p) s₀ →
        τ.SameMember s (StablePBordTuple.toOfDim q) s₀ → ∀ β,
          PBordGamma.total q β =
            PBordGamma.total p β ∩ Prod.snd ⁻¹' boxFamily (PBordGamma.intervals q) := by
  have key : ∀ s s₀, ∀ p : (((PBordGamma n d).obj m).obj K).obj (op ⦋0⦌),
      ∀ q : (((PBordGamma n d).obj m).obj K').obj (op ⦋0⦌),
        σ.SameMember (c s) (StablePBordTuple.toOfDim p) s₀ →
        τ.SameMember s (StablePBordTuple.toOfDim q) s₀ → τ.intervals = J → ∀ β,
          (PBordGamma.total q β =
            PBordGamma.total p β ∩ Prod.snd ⁻¹' boxFamily (PBordGamma.intervals q) ↔
              ∀ e, (e, s) ∈ τ.part β ↔ (e, s) ∈ (σ.restrict c J h).part β) := by
    intro s s₀ p q hp hq hJ β
    have hbox : ∀ x : TotalInf d 0, x.2 ∈ boxFamily (PBordGamma.intervals q) ↔
        (x.2.1, s) ∈ J.box := fun x => by
      rw [show x.2 = (x.2.1, stdToExt s₀) from Prod.ext rfl (extSimplex_zero_eq _ _), ← hJ]
      exact forall_congr' fun i => and_congr (by rw [(hq.1 i 0).1]; rfl)
        (by rw [(hq.1 i (Fin.last _)).2]; rfl)
    rw [Set.ext_iff]
    refine ⟨fun H e => ?_, fun H x => ?_⟩
    · refine (hq.2 e β).trans (((mem_total_iff s₀).symm.trans
        (H (e.1, e.2, stdToExt s₀))).trans ?_)
      exact and_comm.trans (and_congr (hbox _) ((mem_total_iff s₀).trans (hp.2 e β).symm))
    · refine (mem_total_iff s₀).trans (((hq.2 _ β).symm.trans (H _)).trans ?_)
      exact and_comm.trans (and_congr ((hp.2 _ β).trans (mem_total_iff s₀).symm) (hbox x).symm)
  refine ⟨?_, fun ⟨hJ, H⟩ => ?_⟩
  · rintro rfl
    exact ⟨rfl, fun s s₀ p q hp hq β => (key s s₀ p q hp hq rfl β).2 fun _ => Iff.rfl⟩
  · refine BordismFamilyOfDim.ext hJ.symm (funext fun β => Set.ext fun x => ?_)
    let s₀ : Canon.TopologicalSimplex 0 := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
    obtain ⟨p, hp⟩ := exists_sameMember σ (c x.2) s₀
    obtain ⟨q, hq⟩ := exists_sameMember τ x.2 s₀
    exact ((key x.2 s₀ p q hp hq hJ β).1 (H x.2 s₀ p q hp hq β) x.1).symm

end OfDim

section

variable {K K' : (Fin n → SimplexCategory)ᵒᵖ}

/-- **Restriction of a family of bordisms** with as many directions as dimensions: the restricted
family has, over every point, the part of the vertex of the official `Γ`-object of bordisms over the
image point that lies over the box of the smaller intervals. -/
theorem restrict_eq_iff (σ : BordismFamily n m (fun i => (K.unop i).len) l)
    (c : C(Canon.TopologicalSimplex l', Canon.TopologicalSimplex l))
    (J : IntervalGrid (fun i => (K'.unop i).len) l') (h : J.Refines σ.intervals c)
    (τ : BordismFamily n m (fun i => (K'.unop i).len) l') :
    σ.restrict c J h = τ ↔ τ.intervals = J ∧ ∀ s s₀,
      ∀ p : (((PBordGamma n n).obj m).obj K).obj (op ⦋0⦌),
      ∀ q : (((PBordGamma n n).obj m).obj K').obj (op ⦋0⦌),
        σ.SameMember (c s) (restrict p) s₀ → τ.SameMember s (restrict q) s₀ → ∀ β,
          PBordGamma.total q β =
            PBordGamma.total p β ∩ Prod.snd ⁻¹' boxFamily (PBordGamma.intervals q) :=
  Iff.trans ⟨congrArg BordismFamily.toOfDim, eq_of_toOfDim⟩
    (restrictOfDim_eq_iff σ.toOfDim c J h τ.toOfDim)

/-- The **entries** of a tuple of bordisms restrict to the components of the continuous family. -/
theorem restrict_entry {L : SimplexCategoryᵒᵖ} (m : ℕ) (β : Fin m)
    (p : (((PBordGamma n n).obj m).obj K).obj L) :
    restrict (((GammaObject.entry (PBordGamma n n) m β).app K).app L p) =
      BordismFamily.component (a := L.unop) (restrict p) β := by
  refine (restrict_gamma (a := L.unop) _ p).trans ?_
  refine congrArg (fun f => (restrict p).reindex f _ _) (funext fun i => ?_)
  by_cases hi : i = β
  · subst hi
    simp [HigherCat.SegalGamma.segalMorphism, Canon.SegalGamma.proj,
      show finSuccEquiv 1 1 = some 0 from finSuccEquiv_succ 0]
  · simp [HigherCat.SegalGamma.segalMorphism, Canon.SegalGamma.proj, hi, Fin.val_inj]

/-- A grid of continuous families of intervals, pulled back along a continuous map of simplices, is
the grid that has over every point the vertex of the official space of intervals over the image
point. -/
theorem comap_eq_iff (I : IntervalGrid (fun i => (K.unop i).len) l)
    (c : C(Canon.TopologicalSimplex l', Canon.TopologicalSimplex l))
    (J : IntervalGrid (fun i => (K.unop i).len) l') :
    I.comap c = J ↔ ∀ s s₀, ∀ v : ((IntN n).obj K).obj (op ⦋0⦌),
      J.SameAt s (toGrid v) s₀ ↔ I.SameAt (c s) (toGrid v) s₀ := by
  refine ⟨fun h => h ▸ fun _ _ _ => Iff.rfl, fun H => ?_⟩
  let s₀ : Canon.TopologicalSimplex 0 := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  have h : ∀ s, J.SameAt s I (c s) := fun s i t => by
    obtain ⟨v, hv⟩ := (bijective_toGrid n K).2 (J.comap (ContinuousMap.const _ s))
    have hJ : J.SameAt s (toGrid v) s₀ :=
      (show toGrid v = J.comap (ContinuousMap.const _ s) from hv) ▸ fun _ _ => ⟨rfl, rfl⟩
    have hI := (H s s₀ v).1 hJ
    exact ⟨(hJ i t).1.trans (hI i t).1.symm, (hJ i t).2.trans (hI i t).2.symm⟩
  exact funext fun i => IntervalFamily.ext (funext fun t => funext fun s => (h s i t).1.symm)
    (funext fun t => funext fun s => (h s i t).2.symm)

end

end Published3.Links.RestrictedFamilies
