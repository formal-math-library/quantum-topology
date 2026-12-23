/-
Lemmas only: the signed discs of a system of circles with waves about all but one of them.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.FreeHomology.Proofs.LensSystem
import Canon.Lemmas.FurtherNotions.KnotFloer.FreeHomology.Proofs.LensTables

/-!
# Diagrams of waves

A generator of a diagram whose upper circles are waves about the lower ones, but for the last
circles, is a choice of one crossing in every band.  So the diagram is admissible, its generators
have degrees, and for a system of orientations the signed discs that avoid the basepoint cancel.

## Main results

* `FurtherNotions.KnotFloer.bijective_choiceTuple`: the generators.
* `FurtherNotions.KnotFloer.exists_degree_and_hatSigned_eq_zero`: the degrees and the system.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Isotopy
open FarFloer.Based (Systems hatSigned)
open FarFloer.Signs (toBasedData)
open LensTable (IsBandChoice IsFlip choiceTuple lowerCount)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KnotFloer

variable {C : PointedDiagram} {n : ℕ} {a b : Fin (n + 1) → Circle → C.Surface}
  {T : RegionTable (range ∘ a) (range ∘ b) (range C.w) (Fin n × Bool) ((Fin n × Bool) ⊕ Unit)}

/-- A tuple of a choice is a generator. -/
theorem choiceTuple_mem (hT : ∀ c : Fin n × Bool, (T.crossing (.inl c) : C.Surface) ∈
      range (a c.1.castSucc) ∩ range (b c.1.castSucc))
    (hT' : (T.crossing (.inr ()) : C.Surface) ∈ range (a (Fin.last n)) ∩ range (b (Fin.last n)))
    (s : Fin n → Bool) : choiceTuple T s ∈ torus (range ∘ a) ∩ torus (range ∘ b) := by
  refine ⟨⟨_, Fin.lastCases ?_ fun i => ?_, rfl⟩, ⟨_, Fin.lastCases ?_ fun i => ?_, rfl⟩⟩
  · simpa using hT'.1
  · simpa using (hT (i, s i)).1
  · simpa using hT'.2
  · simpa using (hT (i, s i)).2

/-- **The generators** are the tuples of the choices. -/
theorem bijective_choiceTuple (ha : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hT : ∀ c : Fin n × Bool, (T.crossing (.inl c) : C.Surface) ∈
      range (a c.1.castSucc) ∩ range (b c.1.castSucc))
    (hT' : (T.crossing (.inr ()) : C.Surface) ∈ range (a (Fin.last n)) ∩ range (b (Fin.last n))) :
    Bijective fun s : Fin n → Bool => (⟨choiceTuple T s, choiceTuple_mem hT hT' s⟩ :
      ↥(torus (range ∘ a) ∩ torus (range ∘ b))) := by
  classical
  refine ⟨fun s s' h => funext fun i => ?_, fun x => ?_⟩
  · have h₀ : choiceTuple T s = choiceTuple T s' := congrArg Subtype.val h
    have h₁ := LensTable.count_choiceTuple T s' (i, s i)
    rw [← h₀, LensTable.count_choiceTuple T s, if_pos rfl] at h₁
    by_contra hne
    exact one_ne_zero (h₁.trans (if_neg (Ne.symm hne)))
  · obtain ⟨s, hs⟩ := LensTable.exists_eq_choiceTuple T ha (fun c => (hT c).1) hT'.1 x.2
    exact ⟨s, Subtype.ext hs.symm⟩

/-- **No signed discs.**  On a pair of systems with waves about all lower circles but the last the
generators have degrees, and there is a system of orientations with zero differential. -/
theorem exists_degree_and_hatSigned_eq_zero (hk : C.k = 1) (hn : n + 1 = C.d)
    (ha : IsSystem (range C.w) a) (hb : IsSystem (range C.w) b) (hx : Crosses a b)
    (hq : ∀ c i, T.quarter (.inl c) i = (lensQuarter c.2 i).map (Prod.mk c.1))
    (hq' : ∀ i, T.quarter (.inr ()) i = none)
    (hT : ∀ c : Fin n × Bool, (T.crossing (.inl c) : C.Surface) ∈
      range (a c.1.castSucc) ∩ range (b c.1.castSucc))
    (hT' : (T.crossing (.inr ()) : C.Surface) ∈ range (a (Fin.last n)) ∩ range (b (Fin.last n))) :
    (∃ M : (ofSystems hk hn subset_rfl ha hb hx).Generator → ℤ,
      ∀ {x y : (ofSystems hk hn subset_rfl ha hb hx).Generator}
        {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1} {μ : ℤ}
        {f : C.Surface → ℤ}, IsMaslovIndex (range ∘ a) (range ∘ b) φ μ →
        IsDomain (range ∘ a) (range ∘ b) φ f → M x - M y = μ - 2 * ∑ i, f (C.w i)) ∧
      ∀ (A : AnalyticData (ofSystems hk hn subset_rfl ha hb hx))
        {Good : EndomorphismPath 𝓘(ℝ, Fin (n + 1) → ℂ)
          (SymmetricProductSpace C.Surface (n + 1)) → Prop} (_ : A.HoldsForGenericPath Good),
        ∃ J, A.IsPath J ∧ Good J ∧ ∃ o : Systems (toBasedData A), hatSigned o J = 0 := by
  classical
  let D := ofSystems hk hn subset_rfl ha hb hx
  let gen : (Fin n → Bool) → D.Generator := fun s => ⟨choiceTuple T s, choiceTuple_mem hT hT' s⟩
  have hgen : Surjective gen := (bijective_choiceTuple ha.disjoint hT hT').2
  have hlast : ∀ s, (SymmetricProductSpace.points (choiceTuple T s)).count
      (T.crossing (.inr ()) : C.Surface) = 1 := fun s => by
    rw [choiceTuple, DomainBoundary.count_points_mk, Finset.card_filter, Fin.sum_univ_castSucc]
    simp [Subtype.val_injective.eq_iff, T.crossing.injective.eq_iff]
  have hcount : ∀ s (c : Fin n × Bool), (SymmetricProductSpace.points (choiceTuple T s)).count
      (T.crossing (.inl c) : C.Surface) = if s c.1 = c.2 then 1 else 0 := fun s c => by
    exact_mod_cast LensTable.count_choiceTuple T s c
  have hchoice : ∀ s, IsBandChoice T Sum.inl (choiceTuple T s) := fun s => by
    refine ⟨fun p hp => ?_, fun i => ?_⟩
    · obtain ⟨i, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hp
      induction i using Fin.lastCases with
      | last => exact ⟨_, by rw [Fin.snoc_last]⟩
      | cast i => exact ⟨_, by rw [Fin.snoc_castSucc]⟩
    · rw [hcount s (i, true), hcount s (i, false)]
      cases s i <;> rfl
  have hflip : ∀ s i, s i = true →
      IsFlip T Sum.inl (choiceTuple T s) (choiceTuple T (update s i false)) i := by
    rintro s i hi (⟨j, u⟩ | ⟨⟩)
    · rw [hcount _ (j, u), hcount _ (j, u)]
      rcases eq_or_ne j i with rfl | hj
      · cases u <;> simp [hi]
      · simp [hj]
    · rw [hlast, hlast]
      simp
  have hne : ∀ c ∉ range (Sum.inl : Fin n × Bool → (Fin n × Bool) ⊕ Unit), ∀ j,
      T.quarter c j = none := fun c hc => by
    rcases c with c | ⟨⟩
    exacts [absurd (mem_range_self c) hc, hq']
  have hall : ∀ x : D.Generator, IsBandChoice T Sum.inl x.1 := fun x =>
    (hgen x).elim fun s hs => hs ▸ hchoice s
  refine ⟨⟨fun x => -(lowerCount T Sum.inl x.1 : ℤ), fun {x y φ μ f} hμ hf => ?_⟩, fun A Good hG =>
    exists_hatSigned_eq_zero (D := D) Sum.inl_injective hq hne hk hall (fun ⟨i⟩ => by
        show 2 ≤ n + 1
        have := i.pos
        omega) hgen hflip A hG⟩
  have : Subsingleton (Fin C.k) := by rw [hk]; infer_instance
  let m : Fin C.k := ⟨0, by omega⟩
  have h : μ = (lowerCount T Sum.inl y.1 : ℤ) - lowerCount T Sum.inl x.1 + 2 * f (C.w m) :=
    LensTable.maslovIndex_eq_lowerCount (D := D) Sum.inl_injective hq hne hk (hall x) (hall y) hμ hf
      (by
        rintro _ ⟨i, rfl⟩
        rw [Subsingleton.elim i m])
  rw [Fintype.sum_subsingleton _ m, h]
  ring

end FurtherNotions.KnotFloer

end
