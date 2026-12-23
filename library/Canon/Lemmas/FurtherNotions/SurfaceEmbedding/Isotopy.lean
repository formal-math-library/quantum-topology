/-
Isotopies of embedded ribbon graphs over a surface.
-/
import Canon.Lemmas.FurtherNotions.SurfaceEmbedding.Basic
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.FreeEnds

/-!
# Isotopies of embedded ribbon graphs

Isotopies of embedded ribbon graphs can be reversed and composed.

## Main statements

* `FurtherNotions.SurfaceEmbedding.isSmoothFamily_clock`: another clock for a smooth family.
* `FurtherNotions.SurfaceEmbedding.Isotopic.symm`, `FurtherNotions.SurfaceEmbedding.Isotopic.trans`.
-/

open FurtherNotions FurtherNotions.SurfaceDeformation
open Set CategoryTheory MonoidalCategory Function Bundle TopologicalSpace RibbonGraphB
open RibbonGraphB.SurfaceDiagram
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace FurtherNotions.SurfaceEmbedding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

section

variable {m n : ℕ} {T T' : Set ℝ} {γ γ' : Fin m → ℝ × ℝ → M × ℝ} {ν ν' : Fin m → ℝ × ℝ → ℝ × ℝ × ℝ}
  {κ κ' : Fin n → ℝ × ℝ × ℝ → M × ℝ}

/-- A smooth family remains smooth when its times are changed smoothly. -/
theorem isSmoothFamily_clock (hs : IsSmoothFamily T γ ν κ) {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hT : MapsTo k T' T) : IsSmoothFamily T' (fun r p => γ r (k p.1, p.2))
      (fun r p => ν r (k p.1, p.2)) fun c p => κ c (k p.1, p.2) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (k p.1, p.2) := (hk.comp contDiff_fst).prodMk contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (k p.1, p.2) :=
    (hk.comp contDiff_fst).prodMk contDiff_snd
  have h3 : MapsTo (fun p : ℝ × ℝ => (k p.1, p.2)) (T' ×ˢ univ) (T ×ˢ univ) :=
    fun p hp => ⟨hT hp.1, mem_univ _⟩
  have h4 : MapsTo (fun p : ℝ × ℝ × ℝ => (k p.1, p.2)) (T' ×ˢ univ) (T ×ˢ univ) :=
    fun p hp => ⟨hT hp.1, mem_univ _⟩
  exact ⟨fun r => ⟨(hs.strand r).1.comp h1.contMDiff.contMDiffOn h3,
      (hs.strand r).2.comp h1.contDiffOn h3⟩,
    fun r => ⟨(hs.framing r).1.comp h1.contMDiff.contMDiffOn h3,
      (hs.framing r).2.comp h1.contDiffOn h3⟩,
    fun c => ⟨(hs.plaque c).1.comp h2.contMDiff.contMDiffOn h4,
      (hs.plaque c).2.comp h2.contDiffOn h4⟩⟩

/-- Smoothness of a family depends only on its values. -/
theorem isSmoothFamily_congr (hs : IsSmoothFamily T γ ν κ)
    (h : ∀ t ∈ T, (∀ r s, γ' r (t, s) = γ r (t, s) ∧ ν' r (t, s) = ν r (t, s)) ∧
      ∀ c q, κ' c (t, q) = κ c (t, q)) : IsSmoothFamily T γ' ν' κ' := by
  refine ⟨fun r => ⟨(hs.strand r).1.congr fun p hp => ?_, (hs.strand r).2.congr fun p hp => ?_⟩,
    fun r => ⟨(hs.framing r).1.congr fun p hp => ?_, (hs.framing r).2.congr fun p hp => ?_⟩,
    fun c => ⟨(hs.plaque c).1.congr fun p hp => ?_, (hs.plaque c).2.congr fun p hp => ?_⟩⟩
  · rw [((h p.1 hp.1).1 r p.2).1]
  · rw [((h p.1 hp.1).1 r p.2).1]
  · rw [((h p.1 hp.1).1 r p.2).1, ((h p.1 hp.1).1 r p.2).2]
  · rw [((h p.1 hp.1).1 r p.2).2]
  · rw [(h p.1 hp.1).2 c p.2]
  · rw [(h p.1 hp.1).2 c p.2]

/-- A family that is smooth for the times in two open sets is smooth for those in their union. -/
theorem isSmoothFamily_union (hs : IsSmoothFamily T γ ν κ) (hs' : IsSmoothFamily T' γ ν κ)
    (hT : IsOpen T) (hT' : IsOpen T') : IsSmoothFamily (T ∪ T') γ ν κ := by
  have h1 := hT.prod (isOpen_univ (X := ℝ))
  have h2 := hT'.prod (isOpen_univ (X := ℝ))
  have h3 := hT.prod (isOpen_univ (X := ℝ × ℝ))
  have h4 := hT'.prod (isOpen_univ (X := ℝ × ℝ))
  constructor
  all_goals intro r; rw [union_prod]
  · exact ⟨(hs.strand r).1.union_of_isOpen (hs'.strand r).1 h1 h2,
      (hs.strand r).2.union_of_isOpen (hs'.strand r).2 h1 h2⟩
  · exact ⟨(hs.framing r).1.union_of_isOpen (hs'.framing r).1 h1 h2,
      (hs.framing r).2.union_of_isOpen (hs'.framing r).2 h1 h2⟩
  · exact ⟨(hs.plaque r).1.union_of_isOpen (hs'.plaque r).1 h3 h4,
      (hs.plaque r).2.union_of_isOpen (hs'.plaque r).2 h3 h4⟩

end

variable [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  {d d' d'' : Data C M}

/-- An isotopy can be reversed. -/
theorem Isotopic.symm (h : Isotopic U A B d d') : Isotopic U A B d' d := by
  obtain ⟨Γ, x, γ, ν, κ, hs, hE, h0, h1⟩ := h
  have hI : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact ⟨Γ, x, _, _, _, isSmoothFamily_clock hs (contDiff_const.sub contDiff_id) hI,
    fun t ht => hE _ (hI ht), by simpa [dataAt] using h1, by simpa [dataAt] using h0⟩

/-- Isotopies can be composed. -/
theorem Isotopic.trans (h : Isotopic U A B d d') (h' : Isotopic U A B d' d'') :
    Isotopic U A B d d'' := by
  obtain ⟨Γ, x, γ, ν, κ, hs, hE, rfl, h1⟩ := h
  obtain ⟨Γ', x', γ', ν', κ', hs', hE', h0, rfl⟩ := h'
  have e := h1.symm.trans h0
  obtain rfl : Γ = Γ' := congrArg Sigma.fst e
  have e := eq_of_heq (Sigma.mk.inj e).2
  obtain rfl : x = x' := congrArg Prod.fst e
  have eγ (r s) : γ r (1, s) = γ' r (0, s) := congrFun (congrFun (congrArg (fun z => z.2.1) e) r) s
  have eν (r s) : ν r (1, s) = ν' r (0, s) :=
    congrFun (congrFun (congrArg (fun z => z.2.2.1) e) r) s
  have eκ (c q) : κ c (1, q) = κ' c (0, q) :=
    congrFun (congrFun (congrArg (fun z => z.2.2.2) e) c) q
  -- clocks that stand still near the time when the second isotopy takes over
  set a : ℝ → ℝ := fun t => Real.smoothTransition (3 * t) with ha
  set b : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 2) with hb
  have haI (t : ℝ) : a t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hbI (t : ℝ) : b t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have ha1 (t : ℝ) (ht : 1 / 3 < t) : a t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hb0 (t : ℝ) (ht : t < 2 / 3) : b t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have h2 := isSmoothFamily_clock hs (k := a) (T' := Iio (2 / 3))
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)) fun t _ => haI t
  have h3 := isSmoothFamily_clock hs' (k := b) (T' := Ioi (1 / 3))
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
    fun t _ => hbI t
  set γ'' : Fin Γ.ribbons → ℝ × ℝ → M × ℝ := fun r p =>
    if p.1 < 1 / 2 then γ r (a p.1, p.2) else γ' r (b p.1, p.2) with hγ''
  set ν'' : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ := fun r p =>
    if p.1 < 1 / 2 then ν r (a p.1, p.2) else ν' r (b p.1, p.2) with hν''
  set κ'' : Fin Γ.coupons → ℝ × ℝ × ℝ → M × ℝ := fun c p =>
    if p.1 < 1 / 2 then κ c (a p.1, p.2) else κ' c (b p.1, p.2) with hκ''
  have h4 : IsSmoothFamily (Iio (2 / 3)) γ'' ν'' κ'' := by
    refine isSmoothFamily_congr h2 fun t ht => ?_
    by_cases ht' : t < 1 / 2
    · exact ⟨fun r s => ⟨if_pos ht', if_pos ht'⟩, fun c q => if_pos ht'⟩
    · simp only [hγ'', hν'', hκ'', if_neg ht', ha1 t (by linarith), hb0 t ht, eγ, eν, eκ, and_self,
        implies_true]
  have h5 : IsSmoothFamily (Ioi (1 / 3)) γ'' ν'' κ'' := by
    refine isSmoothFamily_congr h3 fun t ht => ?_
    by_cases ht' : t < 1 / 2
    · simp only [hγ'', hν'', hκ'', if_pos ht', ha1 t ht, hb0 t (by linarith), eγ, eν, eκ, and_self,
        implies_true]
    · exact ⟨fun r s => ⟨if_neg ht', if_neg ht'⟩, fun c q => if_neg ht'⟩
  refine ⟨Γ, x, γ'', ν'', κ'', isSmoothFamily_clock
    (isSmoothFamily_union h4 h5 isOpen_Iio isOpen_Ioi) contDiff_id fun t _ => ?_,
    fun t _ => ?_, ?_, ?_⟩
  · rcases lt_or_ge t (2 / 3) with h6 | h6
    · exact Or.inl h6
    · exact Or.inr (show 1 / 3 < t by linarith)
  · by_cases ht' : t < 1 / 2
    · simpa only [id, hγ'', hν'', hκ'', if_pos ht'] using hE _ (haI t)
    · simpa only [id, hγ'', hν'', hκ'', if_neg ht'] using hE' _ (hbI t)
  · simp [dataAt, hγ'', hν'', hκ'', ha, Real.smoothTransition.zero]
  · have : ¬(1 : ℝ) < 1 / 2 := by norm_num
    have hb1 : b 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [dataAt, hγ'', hν'', hκ'', if_neg this, hb1]

end FurtherNotions.SurfaceEmbedding

end
