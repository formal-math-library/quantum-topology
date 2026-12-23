/-
Limits of discs with given ends are unique, and not near buildings.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.CylinderMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.ScaledDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.StarSize

/-!
# Spaces of discs with given ends

Discs with given ends have one size.  If they have limits of two levels, this size bounds the sizes
of the discs that the limits see, and a disc with these ends is all that a limit sees.  So limits
are unique up to symmetries, and no disc is near a building of several discs.

## Main definition

* `KnotContact.Compactness.HasSize`: maps of one size with such limits.

## Main results

* `KnotContact.Compactness.hasSize_cylinderMaps`: discs with given ends.
* `KnotContact.Compactness.HasSize.t2Space`: limits are unique.
* `KnotContact.Compactness.HasSize.exists_notMem`: discs are not near buildings.
-/

open Set Filter Topology UpperHalfPlane
open scoped OnePoint

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι}
  {G : Subgroup ℝˣ} {A B : Set HalfMap} {d d' : ℝ ×ₗ ℤ}

/-- The maps in `A` are discs of size `d`, and this bounds the sizes of the discs that limits of a
subsequence see. -/
structure HasSize (𝒯 : Set Target) (T : Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι)
    (A : Set HalfMap) (d : ℝ ×ₗ ℤ) : Prop where
  isSizedDisc : ∀ u ∈ A, IsSizedDisc 𝒯 T L R V u d
  exists_bound : ∀ u : ℕ → A, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    HasSizeBound 𝒯 T L R V (fun n => (u (φ n)).1) d

theorem HasSize.mono (hA : HasSize 𝒯 T L R V A d) (hB : B ⊆ A) : HasSize 𝒯 T L R V B d :=
  ⟨fun u hu => hA.isSizedDisc u (hB hu), fun u => hA.exists_bound fun n => ⟨u n, hB (u n).2⟩⟩

/-- **Discs with given ends** and a property `P` have one size, and so have their limits of two
levels. -/
theorem hasSize_of_nonempty_starLimit (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) {k : ℕ} {c : ι}
    {e : Fin k → ι} {P : (Fin k → ℝ) → (ℂ → Phase) → Prop}
    (hP : ∀ b u, P b u → IsEndDisc T L R V b c e u)
    (hA : ∀ v ∈ A, ∃ b u, P b u ∧ ∀ z : ℍ, v z = u z)
    (hlim : ∀ (b : ℕ → Fin k → ℝ) (u : ℕ → ℂ → Phase), (∀ n, P (b n) (u n)) →
      Nonempty (StarLimit 𝒯 L R V (fun _ => T) b u c e)) :
    HasSize 𝒯 T L R V A (V.size c - ∑ i, V.size (e i)) where
  isSizedDisc v hv := by
    obtain ⟨b, u, hu, hv⟩ := hA v hv
    obtain ⟨s⟩ := hlim (fun _ => b) (fun _ => u) fun _ => hu
    exact ⟨hT, s.size_pos h, k, b, c, e, u, hP b u hu, rfl, hv⟩
  exists_bound v := by
    choose b u hu hv using fun n => hA _ (v n).2
    obtain ⟨s⟩ := hlim b u hu
    exact ⟨s.index, s.strictMono_index, s.hasSizeBound h hT (fun n => hP _ _ (hu n)) hv⟩

/-- Discs with given ends have one size if they have limits of two levels. -/
theorem hasSize_cylinderMaps (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) {k : ℕ} {c : ι} {e : Fin k → ι}
    (hlim : ∀ (b : ℕ → Fin k → ℝ) (u : ℕ → ℂ → Phase), (∀ n, StrictMono (b n)) →
      (∀ n, IsEndDisc T L R V (b n) c e (u n)) →
        Nonempty (StarLimit 𝒯 L R V (fun _ => T) b u c e)) :
    HasSize 𝒯 T L R V (cylinderMaps T L R V c e) (V.size c - ∑ i, V.size (e i)) :=
  hasSize_of_nonempty_starLimit h hT (P := fun b u => StrictMono b ∧ IsEndDisc T L R V b c e u)
    (fun _ _ => And.right) (fun _ ⟨b, u, hb, hu, hv⟩ => ⟨b, u, ⟨hb, hu⟩, hv⟩)
      fun b u hu => hlim b u (fun n => (hu n).1) fun n => (hu n).2

/-- A target tends to itself under its own scalings. -/
theorem Target.HasScalings.leadsTo (hG : T.HasScalings G) : T.LeadsTo (fun _ => G) T :=
  fun _ _ _ _ hc => ⟨fun n => (hG.isSame_scale (hc n)).1,
    Target.tendstoTarget_of_isSame fun n => (hG.isSame_scale (hc n)).2⟩

/-- One disc is a building. -/
theorem IsSizedDisc.isBuildingOf {u : HalfMap} (hu : IsSizedDisc 𝒯 T L R V u d)
    (hG : T.HasScalings G) : IsBuildingOf 𝒯 T L R V G d (fun _ => G) (fun _ => G) T T
      (κ := Empty) u Empty.elim Empty.elim where
  injective := fun i => i.elim
  leadsTo := ⟨hG.leadsTo, hG.leadsTo⟩
  mul_mem _ _ hr := ⟨fun _ => G.mul_mem hr, fun _ => G.mul_mem hr⟩
  exists_size := ⟨d, Empty.elim, hu, fun i => i.elim, by simp⟩

namespace HasSize

variable (hA : HasSize 𝒯 T L R V A d) (hG : T.HasScalings G)
include hA hG

/-- **Limits of discs with given ends** are unique up to symmetries. -/
theorem t2Space : T2Space (MapModuli G A) := by
  refine t2Space_iff_disjoint_nhds.2 fun q q' hq => ?_
  obtain ⟨u, rfl⟩ := Quotient.exists_rep q
  obtain ⟨u', rfl⟩ := Quotient.exists_rep q'
  by_contra hdis
  refine hq (MapModuli.mk_eq_mk.2 ?_)
  obtain ⟨σ, g, s, -, H⟩ := exists_eq_of_nonempty hA.exists_bound
    ((hA.isSizedDisc u u.2).isBuildingOf hG) ((hA.isSizedDisc u' u'.2).isBuildingOf hG)
    (y := Empty.elim) (y' := Empty.elim) fun ε hε =>
      not_disjoint_iff_nonempty_inter.1 fun h => hdis (Filter.disjoint_iff.2
        ⟨_, buildingNhd_mem_nhds u _ _ _ _ hε, _, buildingNhd_mem_nhds u' _ _ _ _ hε, h⟩)
  obtain ⟨hs, h1, ⟨_, c, c', -, -, hc, hlim⟩, -⟩ := H none
  have h2 : σ none = none := Option.eq_none_iff_forall_ne_some.2 fun i => i.elim
  rw [h2] at h1 hc
  refine ⟨g none, Units.mk0 (s none) hs.ne', ?_, h1.symm⟩
  obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := hG
  · exact hs
  · simp only [Option.elim, SetLike.mem_coe, Subgroup.mem_bot] at hc
    simp only [hc, Units.val_one, div_one] at hlim
    exact Units.ext (tendsto_nhds_unique hlim tendsto_const_nhds)

/-- **No disc is near a building** of several discs. -/
theorem exists_notMem {κ : Type} [Fintype κ] [Nonempty κ] {S S' : ℝ → Set ℝˣ} {T₀ T₁ : Target}
    {D : HalfMap} {E : κ → HalfMap} {x y : κ → OnePoint ℝ}
    (hD : IsBuildingOf 𝒯 T L R V G d' S S' T₀ T₁ D E x) (q : MapModuli G A) :
    ∃ ε > 0, ∀ᶠ q' in 𝓝 q, q' ∉ buildingNhd (S ε) (S' ε) A D E x y ε := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep q
  by_contra! hf
  obtain ⟨σ, -, -, hσ, -⟩ := exists_eq_of_nonempty hA.exists_bound
    ((hA.isSizedDisc u u.2).isBuildingOf hG) hD (y := Empty.elim) (y' := y) fun ε hε => by
      obtain ⟨q, hq⟩ := ((hf ε hε).and_eventually (buildingNhd_mem_nhds u (κ := Empty)
        G Empty.elim Empty.elim Empty.elim hε)).exists
      exact ⟨q, hq.2, hq.1⟩
  obtain ⟨i⟩ := ‹Nonempty κ›
  cases hσ (Subsingleton.elim (σ none) (σ (some i)))

end HasSize

end KnotContact.Compactness

end
