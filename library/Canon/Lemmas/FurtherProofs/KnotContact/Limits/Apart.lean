/-
Buildings to which the same maps run agree.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.UniqueLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.MapTopology
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Boundary
import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Buildings are apart

A building consists of a central disc and of discs that hang at points of its boundary.  The size of
a disc is its energy, and where energies agree the number of its punctures.  Assume that discs which
limits of maps see from different places are together at most as large as the discs of a building.
If the maps run to this building and to another one, each disc of the second building is one of the
first, up to a symmetry of the half plane and a scaling, and these symmetries carry the boundary
points of the second building to those of the first.

## Main definitions

* `KnotContact.Compactness.IsSizedDisc`: the size of a disc.
* `KnotContact.Compactness.HasSizeBound`: a bound for the discs that limits see.
* `KnotContact.Compactness.IsBuildingOf`: buildings.

## Main results

* `KnotContact.exists_places`: the places from which maps see the discs of a building.
* `KnotContact.Compactness.exists_eq_of_nonempty`: buildings are apart.
* `KnotContact.buildingNhd_mem_nhds`: a building of one disc.
-/

open Set Filter Topology UpperHalfPlane Bornology
open scoped MatrixGroups OnePoint

noncomputable section

namespace KnotContact

/-- Maps that run to a building converge to its discs, seen from places whose positions to each
other are those of the building. -/
theorem exists_places {S S' : ℝ → Set ℝˣ} {κ : Type*} {D : HalfMap} {E : κ → HalfMap}
    {x y : κ → OnePoint ℝ} {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε' : Tendsto ε atTop (𝓝 0))
    {u : ℕ → HalfMap} (hu : ∀ n, IsNearBuilding (S (ε n)) (S' (ε n)) D E x y (ε n) (u n)) :
    ∃ (g : ℕ → Option κ → SL(2, ℝ)) (c : ℕ → Option κ → ℝˣ),
      (∀ n a, c n a ∈ a.elim S (fun _ => S') (ε n)) ∧
      (∀ a, Tendsto (fun n => (u n).move (g n a) (c n a)) atTop (𝓝 (a.elim D E))) ∧
      (∀ a b, b ≠ a → a = none ∨ b = none →
        Tendsto (fun n => ((((g n a)⁻¹ * g n b) • I : ℍ) : ℂ)) atTop
          (boundaryFilter (a.elim (b.elim (∞ : OnePoint ℝ) x) y))) ∧
      (Function.Injective x → ∀ a b, a ≠ b →
        Tendsto (fun n => (g n a)⁻¹ * g n b) atTop (cocompact SL(2, ℝ))) := by
  choose g c hc hD h c' hc' hx hy hE using hu
  have hlim {v : ℕ → HalfMap} {w : HalfMap} (hv : ∀ n, IsNearMap (ε n) (v n) w) :
      Tendsto v atTop (𝓝 w) := tendsto_iff_isNearMap.2 fun δ hδ => by
    filter_upwards [hε'.eventually_le_const hδ] with n hn using (hv n).mono (hε n) hn
  have h1 (a b : Option κ) (hab : b ≠ a) (h2 : a = none ∨ b = none) :
      Tendsto (fun n => ((((Option.elim a (g n) fun i => g n * h n i)⁻¹ *
        Option.elim b (g n) fun i => g n * h n i) • I : ℍ) : ℂ)) atTop
          (boundaryFilter (a.elim (b.elim (∞ : OnePoint ℝ) x) y)) := by
    cases a with
    | none => cases b with
      | none => exact absurd rfl hab
      | some i => simpa using tendsto_boundaryFilter hε hε' fun n => hx n i
    | some i => cases b with
      | none => simpa using tendsto_boundaryFilter hε hε' fun n => hy n i
      | some j => simp at h2
  refine ⟨fun n a => a.elim (g n) fun i => g n * h n i, fun n a => a.elim (c n) (c' n), ?_, ?_, h1,
    fun hinj a b hab => ?_⟩
  · rintro n (_ | i)
    exacts [hc n, hc' n i]
  · rintro (_ | i)
    exacts [hlim hD, hlim fun n => hE n i]
  · by_cases h2 : a = none ∨ b = none
    · exact Compactness.tendsto_cocompact_iff_smul.2
        (tendsto_cocompact_of_boundaryFilter (h1 a b hab.symm h2))
    · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ : (∃ i, a = some i) ∧ ∃ j, b = some j := by
        simpa [Option.ne_none_iff_exists', not_or] using h2
      simpa using tendsto_cocompact_of_ne (hinj.ne fun h => hab (congrArg some h))
        (tendsto_boundaryFilter hε hε' fun n => hx n i)
        (tendsto_boundaryFilter hε hε' fun n => hx n j)

namespace Compactness

variable {ι : Type*}

/-- What a cylinder at infinity adds to the size of a disc, and one at a puncture takes away.  The
size is the energy, and, where energies agree, the number of the finite punctures less one. -/
def Cylinders.size (V : Cylinders ι) (i : ι) : ℝ ×ₗ ℤ :=
  toLex (V.action i, -1)

/-- The map `W` is a disc of size `d` for the target `T`, and no cylinder: these have size zero. -/
def IsSizedDisc (𝒯 : Set Target) (T : Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι)
    (W : HalfMap) (d : ℝ ×ₗ ℤ) : Prop :=
  T ∈ 𝒯 ∧ 0 < d ∧ ∃ (m : ℕ) (b : Fin m → ℝ) (c : ι) (e : Fin m → ι) (w : ℂ → Phase),
    IsEndDisc T L R V b c e w ∧ V.size c - ∑ i, V.size (e i) = d ∧ ∀ z : ℍ, W z = w z

/-- Discs that limits of the maps `U n` see from different places have together at most the size
`d`. -/
def HasSizeBound (𝒯 : Set Target) (T : Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι)
    (U : ℕ → HalfMap) (d : ℝ ×ₗ ℤ) : Prop :=
  ∀ (φ : ℕ → ℕ) (α : Type) [Fintype α] (T' : α → Target) (W : α → HalfMap) (d' : α → ℝ ×ₗ ℤ)
    (g : ℕ → α → SL(2, ℝ)) (p : ℕ → α → ℝ), StrictMono φ →
    (∀ i, IsSizedDisc 𝒯 (T' i) L R V (W i) (d' i)) → (∀ n i, 0 < p n i) →
    (∀ i, TendstoTarget (fun n => T.scale (p n i)⁻¹) (T' i)) →
    (∀ i, Tendsto (fun n => (U (φ n)).move (g n i) (p n i)) atTop (𝓝 (W i))) →
    (∀ i j, i ≠ j → Tendsto (fun n => (g n i)⁻¹ * g n j) atTop (cocompact SL(2, ℝ))) →
    ∑ i, d' i ≤ d

/-- The target `T` tends to `T'` under the inverses of the scalings `S ε`, as `ε` tends to zero. -/
def Target.LeadsTo (T : Target) (S : ℝ → Set ℝˣ) (T' : Target) : Prop :=
  ∀ (ε : ℕ → ℝ) (c : ℕ → ℝˣ), (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) → (∀ n, c n ∈ S (ε n)) →
    (∀ n, 0 < (c n : ℝ)) ∧ TendstoTarget (fun n => T.scale (c n : ℝ)⁻¹) T'

/-- The discs of a building, the central one `D` and `E i` at its boundary points `x i`, are seen at
the scalings `S ε` and `S' ε`, where the target `T` tends to `T₀` and `T₁`.  Together they have the
size `d`. -/
structure IsBuildingOf (𝒯 : Set Target) (T : Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι)
    (G : Subgroup ℝˣ) (d : ℝ ×ₗ ℤ) (S S' : ℝ → Set ℝˣ) (T₀ T₁ : Target) {κ : Type} [Fintype κ]
    (D : HalfMap) (E : κ → HalfMap) (x : κ → OnePoint ℝ) : Prop where
  /-- The boundary points are different. -/
  injective : Function.Injective x
  /-- The targets. -/
  leadsTo : T.LeadsTo S T₀ ∧ T.LeadsTo S' T₁
  /-- The symmetries keep the scalings. -/
  mul_mem : ∀ ε, ∀ r ∈ G, (∀ c ∈ S ε, r * c ∈ S ε) ∧ ∀ c ∈ S' ε, r * c ∈ S' ε
  /-- The discs have sizes. -/
  exists_size : ∃ (d₀ : ℝ ×ₗ ℤ) (d₁ : κ → ℝ ×ₗ ℤ), IsSizedDisc 𝒯 T₀ L R V D d₀ ∧
    (∀ i, IsSizedDisc 𝒯 T₁ L R V (E i) (d₁ i)) ∧ d₀ + ∑ i, d₁ i = d

variable {𝒯 : Set Target} {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι}

theorem IsSizedDisc.mem_punctured {W : HalfMap} {d : ℝ ×ₗ ℤ} (h : IsSizedDisc 𝒯 T L R V W d)
    (z : ℍ) : W z ∈ punctured := by
  obtain ⟨-, -, m, b, c, e, w, hw, -, hW⟩ := h
  exact hW z ▸ hw.snd_ne_zero z

/-- **Buildings are apart.**  If two buildings have common curves in all their neighbourhoods, and
the limits of these curves see no discs but those of the first one, they agree: each disc of the
second one is a disc of the first one up to a symmetry, seen at scalings of the same order, and
these symmetries carry the places of the discs to each other. -/
theorem exists_eq_of_nonempty {G : Subgroup ℝˣ} {A : Set HalfMap} {d d' : ℝ ×ₗ ℤ}
    (hA : ∀ u : ℕ → A, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      HasSizeBound 𝒯 T L R V (fun n => (u (φ n)).1) d)
    {κ κ' : Type} [Fintype κ] [Fintype κ'] {S S' P P' : ℝ → Set ℝˣ} {T₀ T₁ T₀' T₁' : Target}
    {D D' : HalfMap} {E : κ → HalfMap} {E' : κ' → HalfMap} {x y : κ → OnePoint ℝ}
    {x' y' : κ' → OnePoint ℝ} (hD : IsBuildingOf 𝒯 T L R V G d S S' T₀ T₁ D E x)
    (hD' : IsBuildingOf 𝒯 T L R V G d' P P' T₀' T₁' D' E' x')
    (hmeet : ∀ ε > 0, (buildingNhd (S ε) (S' ε) A D E x y ε ∩
      buildingNhd (P ε) (P' ε) A D' E' x' y' ε : Set (MapModuli G A)).Nonempty) :
    ∃ (σ : Option κ' → Option κ) (g : Option κ' → SL(2, ℝ)) (s : Option κ' → ℝ),
      Function.Injective σ ∧ ∀ a, 0 < s a ∧
        a.elim D' E' = ((σ a).elim D E).move (g a) (s a) ∧
        (∃ (ε : ℕ → ℝ) (c c' : ℕ → ℝˣ), (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
          (∀ n, c n ∈ (σ a).elim S (fun _ => S') (ε n) ∧ c' n ∈ a.elim P (fun _ => P') (ε n)) ∧
          Tendsto (fun n => (c' n / c n : ℝ)) atTop (𝓝 (s a))) ∧
        ∀ b ≠ a, a = none ∨ b = none → σ a = none ∨ σ b = none →
          (g a : GL (Fin 2) ℝ) • a.elim (b.elim (∞ : OnePoint ℝ) x') y' =
            (σ a).elim ((σ b).elim (∞ : OnePoint ℝ) x) y := by
  classical
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := Nat.one_div_pos_of_nat
  choose v hv using fun n => hmeet (ε n) (hε n)
  choose u hu huv using fun n => (hv n).1
  choose u' hu' huv' using fun n => (hv n).2
  choose k r hr hk using fun n => MapModuli.mk_eq_mk.1 ((huv n).trans (huv' n).symm)
  obtain ⟨χ, hχ, hbound⟩ := hA u
  have hε' : Tendsto (fun n => ε (χ n)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hχ.tendsto_atTop
  obtain ⟨g, c, hc, hconv, hpt, hap⟩ := exists_places (fun n => hε (χ n)) hε' fun n => hu (χ n)
  obtain ⟨h', c', hc', hconv', hpt', hap'⟩ :=
    exists_places (fun n => hε (χ n)) hε' fun n => hu' (χ n)
  -- the second building, seen from the maps of the first one
  set g' : ℕ → Option κ' → SL(2, ℝ) := fun n a => k (χ n) * h' n a with hg'
  have hrel (n : ℕ) (a b : Option κ') : (g' n a)⁻¹ * g' n b = (h' n a)⁻¹ * h' n b := by
    simp [hg', mul_assoc]
  have hc'' (n : ℕ) (a : Option κ') : r (χ n) * c' n a ∈ a.elim P (fun _ => P') (ε (χ n)) := by
    have h1 := hD'.mul_mem (ε (χ n)) (r (χ n)) (hr (χ n))
    have h2 := hc' n a
    cases a with
    | none => exact h1.1 _ h2
    | some i => exact h1.2 _ h2
  have hconv'' (a : Option κ') : Tendsto
      (fun n => (u (χ n)).1.move (g' n a) (r (χ n) * c' n a : ℝˣ)) atTop (𝓝 (a.elim D' E')) :=
    (hconv' a).congr fun n => by
      rw [← hk (χ n), HalfMap.move_move, Units.val_mul, mul_comm]
  have hl (i : Option κ) := (by cases i; exacts [hD.leadsTo.1, hD.leadsTo.2] :
    T.LeadsTo (i.elim S fun _ => S') (i.elim T₀ fun _ => T₁)) (fun n => ε (χ n))
      (fun n => c n i) (fun n => hε _) hε' fun n => hc n i
  have hl' (a : Option κ') := (by cases a; exacts [hD'.leadsTo.1, hD'.leadsTo.2] :
    T.LeadsTo (a.elim P fun _ => P') (a.elim T₀' fun _ => T₁')) (fun n => ε (χ n))
      (fun n => r (χ n) * c' n a) (fun n => hε _) hε' fun n => hc'' n a
  obtain ⟨d₀, d₁, hd₀, hd₁, hd⟩ := hD.exists_size
  obtain ⟨d₀', d₁', hd₀', hd₁', -⟩ := hD'.exists_size
  have hs (i : Option κ) : IsSizedDisc 𝒯 (i.elim T₀ fun _ => T₁) L R V (i.elim D E)
      (i.elim d₀ d₁) := by
    cases i
    exacts [hd₀, hd₁ _]
  have hs' (a : Option κ') : IsSizedDisc 𝒯 (a.elim T₀' fun _ => T₁') L R V (a.elim D' E')
      (a.elim d₀' d₁') := by
    cases a
    exacts [hd₀', hd₁' _]
  -- a common subsequence
  obtain ⟨φ, hφ, hall⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ a : Option κ', ∃ (i : Option κ)
      (g₀ : SL(2, ℝ)) (s₀ : ℝ), 0 < s₀ ∧
        Tendsto (fun n => (g (φ n) i)⁻¹ * g' (φ n) a) atTop (𝓝 g₀) ∧
        Tendsto (fun n => ((r (χ (φ n)) * c' (φ n) a : ℝˣ) / c (φ n) i : ℝ)) atTop (𝓝 s₀) ∧
        a.elim D' E' = (i.elim D E).move g₀ s₀ := by
    suffices h1 : ∀ t : Finset (Option κ'), ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ a ∈ t, ∃ (i : Option κ)
      (g₀ : SL(2, ℝ)) (s₀ : ℝ), 0 < s₀ ∧
        Tendsto (fun n => (g (φ n) i)⁻¹ * g' (φ n) a) atTop (𝓝 g₀) ∧
        Tendsto (fun n => ((r (χ (φ n)) * c' (φ n) a : ℝˣ) / c (φ n) i : ℝ)) atTop (𝓝 s₀) ∧
        a.elim D' E' = (i.elim D E).move g₀ s₀ from by simpa using h1 Finset.univ
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | insert a t _ ih =>
      obtain ⟨φ, hφ, ih⟩ := ih
      have hφ' := hφ.tendsto_atTop
      obtain ⟨i, hi⟩ : ∃ i, ¬ Tendsto (fun n => (g (φ n) i)⁻¹ * g' (φ n) a) atTop
          (cocompact SL(2, ℝ)) := by
        by_contra! hi
        refine (lt_add_of_pos_left d (hs' a).2.1).not_ge ?_
        have h1 := hbound φ (Option (Option κ)) (fun i => i.elim (a.elim T₀' fun _ => T₁') fun i =>
          i.elim T₀ fun _ => T₁) (fun i => i.elim (a.elim D' E') fun i => i.elim D E)
          (fun i => i.elim (a.elim d₀' d₁') fun i => i.elim d₀ d₁)
          (fun n i => i.elim (g' (φ n) a) (g (φ n)))
          (fun n i => i.elim (r (χ (φ n)) * c' (φ n) a : ℝˣ) fun i => c (φ n) i) hφ ?_ ?_ ?_ ?_ ?_
        · rw [Fintype.sum_option, Fintype.sum_option] at h1
          exact hd ▸ h1
        · rintro (_ | i)
          exacts [hs' a, hs i]
        · rintro n (_ | i)
          exacts [(hl' a).1 _, (hl i).1 _]
        · rintro (_ | i)
          exacts [⟨(hl' a).2.1.comp hφ', (hl' a).2.2.comp hφ'⟩,
            ⟨(hl i).2.1.comp hφ', (hl i).2.2.comp hφ'⟩]
        · rintro (_ | i)
          exacts [(hconv'' a).comp hφ', (hconv i).comp hφ']
        · rintro (_ | i) (_ | j) hij
          · exact absurd rfl hij
          · exact tendsto_cocompact_symm (hi j)
          · exact hi i
          · exact (hap hD.injective i j fun h => hij (h ▸ rfl)).comp hφ'
      obtain ⟨ψ, hψ, g₀, s₀, hs₀, h1, h2, h3⟩ := exists_tendsto_of_not_cocompact
        (fun n => div_pos ((hl' a).1 (φ n)) ((hl i).1 (φ n))) (hs i).mem_punctured
        (hs' a).mem_punctured ((hconv i).comp hφ') (((hconv'' a).comp hφ').congr fun n => by
          rw [Function.comp_apply, Function.comp_apply, HalfMap.move_move, mul_inv_cancel_left,
            div_mul_cancel₀ _ ((hl i).1 (φ n)).ne']) hi
      refine ⟨φ ∘ ψ, hφ.comp hψ, fun b hb => ?_⟩
      obtain rfl | hb := Finset.mem_insert.1 hb
      · exact ⟨i, g₀, s₀, hs₀, h1, h2, h3⟩
      · obtain ⟨j, g₁, s₁, hs₁, h4, h5, h6⟩ := ih b hb
        exact ⟨j, g₁, s₁, hs₁, h4.comp hψ.tendsto_atTop, h5.comp hψ.tendsto_atTop, h6⟩
  choose σ g₀ s₀ hs₀ hg₀ hr₀ hW using hall
  have hσ : Function.Injective σ := fun a b hab => by
    by_contra hne
    have h1 := tendsto_cocompact_iff_smul.1 ((hap' hD'.injective a b hne).comp hφ.tendsto_atTop)
    refine h1.not_tendsto (disjoint_nhds_cocompact (((g₀ a)⁻¹ * g₀ b) • I)).symm ?_
    refine Tendsto.congr (fun n => ?_) (((hg₀ a).inv.mul (hg₀ b)).smul_const I)
    rw [Function.comp_apply, ← hrel, hab]
    simp [mul_assoc]
  refine ⟨σ, g₀, s₀, hσ, fun a => ⟨hs₀ a, hW a, ⟨fun n => ε (χ (φ n)), fun n => c (φ n) (σ a),
    fun n => r (χ (φ n)) * c' (φ n) a, fun n => hε _, hε'.comp hφ.tendsto_atTop,
    fun n => ⟨hc _ _, hc'' _ _⟩, hr₀ a⟩, fun b hab h1 h2 => ?_⟩⟩
  -- the place of the disc `b` of the second building, seen from the disc `σ a` of the first one
  have h3 : Tendsto (fun n => ((((g (φ n) (σ a))⁻¹ * g' (φ n) b) • I : ℍ) : ℂ)) atTop
      (boundaryFilter ((g₀ a : GL (Fin 2) ℝ) • a.elim (b.elim (∞ : OnePoint ℝ) x') y')) := by
    refine Tendsto.congr (fun n => ?_) (tendsto_boundaryFilter_smul
      ((hpt' a b hab h1).comp hφ.tendsto_atTop) (hg₀ a))
    rw [smul_smul, ← hrel, mul_assoc, mul_inv_cancel_left]
  obtain ⟨C, hC⟩ := (((hg₀ b).smul_const I).dist (tendsto_const_nhds (x := I))).bddAbove_range
  by_contra hne
  refine (tendsto_boundaryFilter_of_dist_le ((hpt (σ a) (σ b) (hσ.ne hab) h2).comp
    hφ.tendsto_atTop) (w := fun n => ((g (φ n) (σ a))⁻¹ * g' (φ n) b) • I) (C := C) ?_).not_tendsto
      (disjoint_boundaryFilter (Ne.symm hne)) h3
  refine .of_forall fun n => (le_of_eq ?_).trans (hC (mem_range_self n))
  rw [mul_smul, mul_smul, dist_smul, dist_comm, ← dist_smul (g (φ n) (σ b))⁻¹, inv_smul_smul,
    smul_smul]

end Compactness

/-- The maps near a map in `A`, up to symmetries, are a neighbourhood of its class. -/
theorem buildingNhd_mem_nhds {G : Subgroup ℝˣ} {A : Set HalfMap} (u : A) {κ : Type*} [IsEmpty κ]
    (S' : Set ℝˣ) (E : κ → HalfMap) (x y : κ → OnePoint ℝ) {ε : ℝ} (hε : 0 < ε) :
    buildingNhd G S' A u E x y ε ∈ 𝓝 (MapModuli.mk G u) := by
  have h1 : {v | IsNearMap ε v u} ∈ 𝓝 u.1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1
      (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 (tendsto_id (x := 𝓝 u.1)) _
        (isCompact_setOf_norm_le_inv hε)) ε hε] with v hv z hz hz'
    rw [← dist_eq_norm, dist_comm]
    exact hv z ⟨hz, hz'⟩
  obtain ⟨N, hN, hNo, hu⟩ := mem_nhds_iff.1 h1
  -- the maps that are in `N` up to a symmetry
  let B : Set A := {v | ∃ (g : SL(2, ℝ)) (c : ℝˣ), c ∈ G ∧ v.1.move g c ∈ N}
  have h2 : IsOpen B := by
    simp only [B, ofPred_exists, ofPred_and]
    exact isOpen_iUnion fun g => isOpen_iUnion fun c => isOpen_const.inter
      (hNo.preimage ((HalfMap.continuous_move g c).comp continuous_subtype_val))
  refine mem_nhds_iff.2 ⟨MapModuli.mk G '' B, image_mono fun v ⟨g, c, hc, hv⟩ =>
    ⟨g, c, hc, hN hv, isEmptyElim⟩, isOpen_coinduced.2 ?_,
      mem_image_of_mem _ ⟨1, 1, G.one_mem, by rwa [Units.val_one, HalfMap.move_one]⟩⟩
  convert h2
  refine subset_antisymm ?_ (subset_preimage_image _ B)
  rintro v ⟨w, ⟨g, c, hc, hw⟩, hvw⟩
  obtain ⟨k, d, hd, h3⟩ := MapModuli.mk_eq_mk.1 hvw.symm
  refine ⟨k * g, c * d, G.mul_mem hc hd, ?_⟩
  rwa [Units.val_mul, ← HalfMap.move_move, h3]

end KnotContact
