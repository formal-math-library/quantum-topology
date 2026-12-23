/-
The cover cut along a subset with two sides is a reglued double cover.
-/
import Canon.InstantonFloer.RegluedCover
import Canon.InstantonFloer.RegluedDoubleCover
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Topology.Connected.Basic

/-!
# The cover of sheet labellings is a reglued double cover

Near a point of a subset `C` with two sides there are exactly two sheet labellings, one the
negative of the other, and away from a closed `C` a labelling is locally constant.  So the
projection of `SingularInstanton.RegluedCover C` is a covering map with two points over each
point, and its labels are those of a reglued double cover.

## Main results

* `SingularInstanton.RegluedCover.isRegluedDoubleCover`: the cover is a reglued double cover.
-/

open Filter Set Topology

namespace SingularInstanton

variable {S : Type} [TopologicalSpace S]

/-- The set `C` has *two sides* near each of its points: every point of `C` has arbitrarily small
open neighbourhoods that `C` cuts into two open connected pieces, each of them coming up to every
point of `C` in the neighbourhood, as a curve on a surface does. -/
def HasTwoSides (C : Set S) : Prop :=
  ∀ c ∈ C, ∀ N ∈ 𝓝 c, ∃ U ⊆ N, IsOpen U ∧ c ∈ U ∧ ∃ A B : Set S, IsOpen A ∧ IsOpen B ∧
    IsPreconnected A ∧ IsPreconnected B ∧ Disjoint A B ∧ U \ C = A ∪ B ∧
      U ∩ C ⊆ closure A ∩ closure B

variable {C U V : Set S} {η η' : S → ℤˣ}

/-- The two labels are each other's negatives. -/
theorem units_int_eq_or (i j : ℤˣ) : j = i ∨ j = -i := by
  rcases Int.units_eq_one_or i with rfl | rfl <;> rcases Int.units_eq_one_or j with rfl | rfl <;>
    simp

/-- A sign is its own inverse. -/
theorem units_int_mul_self (i : ℤˣ) : i * i = 1 := by
  rcases Int.units_eq_one_or i with rfl | rfl <;> rfl

/-- A sheet labelling with all labels multiplied by a sign is a sheet labelling: the other
sheet. -/
theorem IsSheetLabelling.mul (h : IsSheetLabelling C U η) (i : ℤˣ) :
    IsSheetLabelling C U fun x => i * η x := by
  refine ⟨h.isOpen, fun x hx => (h.eventually_eq x hx).mono fun _ hy => congrArg (i * ·) hy,
    fun c hc k => closure_mono ?_ (h.mem_closure c hc (i * k))⟩
  rintro x ⟨hx, hxi⟩
  refine ⟨hx, ?_⟩
  show i * η x = k
  rw [hxi, ← mul_assoc, units_int_mul_self, one_mul]

/-- A sheet labelling is constant on a connected open set off the cut. -/
theorem IsSheetLabelling.eq_of_isPreconnected (h : IsSheetLabelling C U η) {A : Set S}
    (hA : IsOpen A) (hpre : IsPreconnected A) (hAU : A ⊆ U \ C) {x y : S} (hx : x ∈ A)
    (hy : y ∈ A) : η x = η y := by
  have hloc : ∀ a ∈ A, ∀ᶠ b in 𝓝 a, η b = η a := fun a ha => by
    have hmem : A ∈ 𝓝 a := hA.mem_nhds ha
    filter_upwards [eventually_nhdsWithin_iff.1 (h.eventually_eq a (hAU ha)), hmem] with b hb hbA
    exact hb (hAU hbA).2
  have hopen : ∀ P : ℤˣ → Prop, IsOpen {a ∈ A | P (η a)} := fun P =>
    isOpen_iff_mem_nhds.2 fun a ⟨ha, hP⟩ => by
      filter_upwards [hloc a ha, hA.mem_nhds ha] with b hb hbA
      exact ⟨hbA, hb ▸ hP⟩
  by_contra hne
  obtain ⟨a, -, ⟨-, h1⟩, -, h2⟩ := hpre _ _ (hopen (· = η x)) (hopen (· ≠ η x))
    (fun a ha => by
      rcases eq_or_ne (η a) (η x) with h' | h'
      · exact Or.inl ⟨ha, h'⟩
      · exact Or.inr ⟨ha, h'⟩)
    ⟨x, hx, hx, rfl⟩ ⟨y, hy, hy, Ne.symm hne⟩
  exact h2 h1

namespace RegluedCover

/-- The sign `1` on the piece `A` and `-1` elsewhere. -/
noncomputable def sideLabel (A : Set S) (x : S) : ℤˣ :=
  open Classical in if x ∈ A then 1 else -1

/-- The signs of the two sides of the cut are a sheet labelling, and every sheet labelling on a
larger set is this one or its negative there. -/
theorem exists_standard (hC : HasTwoSides C) {c : S} (hc : c ∈ C) {N : Set S} (hN : N ∈ 𝓝 c) :
    ∃ U ⊆ N, c ∈ U ∧ ∃ η₀, IsSheetLabelling C U η₀ ∧ ∀ V η, IsSheetLabelling C V η → U ⊆ V →
      ∃ i : ℤˣ, EqOn η (fun x => i * η₀ x) (U \ C) := by
  obtain ⟨U, hUN, hU, hcU, A, B, hA, hB, hpA, hpB, hdisj, hAB, hcl⟩ := hC c hc N hN
  have hη₀A : ∀ x ∈ A, sideLabel A x = 1 := fun x hx => if_pos hx
  have hη₀B : ∀ x ∈ B, sideLabel A x = -1 := fun x hx =>
    if_neg fun hxA => Set.disjoint_left.1 hdisj hxA hx
  refine ⟨U, hUN, hcU, sideLabel A, ⟨hU, fun x hx => ?_, fun d hd i => ?_⟩, fun V η h hUV => ?_⟩
  · rw [hAB] at hx
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    rcases hx with hx | hx
    · filter_upwards [hA.mem_nhds hx] with y hy
      rw [hη₀A y hy, hη₀A x hx]
    · filter_upwards [hB.mem_nhds hx] with y hy
      rw [hη₀B y hy, hη₀B x hx]
  · rcases Int.units_eq_one_or i with rfl | rfl
    · refine closure_mono ?_ (hcl hd).1
      exact fun x hx => ⟨hAB ▸ Or.inl hx, hη₀A x hx⟩
    · refine closure_mono ?_ (hcl hd).2
      exact fun x hx => ⟨hAB ▸ Or.inr hx, hη₀B x hx⟩
  · have hAV : A ⊆ V \ C := fun x hx => by
      have : x ∈ U \ C := hAB ▸ Or.inl hx
      exact ⟨hUV this.1, this.2⟩
    have hBV : B ⊆ V \ C := fun x hx => by
      have : x ∈ U \ C := hAB ▸ Or.inr hx
      exact ⟨hUV this.1, this.2⟩
    obtain ⟨a, ha⟩ : A.Nonempty := closure_nonempty_iff.1 ⟨c, (hcl ⟨hcU, hc⟩).1⟩
    obtain ⟨b, hb⟩ : B.Nonempty := closure_nonempty_iff.1 ⟨c, (hcl ⟨hcU, hc⟩).2⟩
    have hηA : ∀ x ∈ A, η x = η a := fun x hx => h.eq_of_isPreconnected hA hpA hAV hx ha
    have hηB : ∀ x ∈ B, η x = η b := fun x hx => h.eq_of_isPreconnected hB hpB hBV hx hb
    have hne : η b = -η a := by
      refine (units_int_eq_or (η a) (η b)).resolve_left fun heq => ?_
      obtain ⟨x, hxU, hx, hxi⟩ :=
        mem_closure_iff.1 (h.mem_closure c ⟨hUV hcU, hc⟩ (-η a)) U hU hcU
      have hxAB : x ∈ A ∪ B := hAB ▸ ⟨hxU, hx.2⟩
      have hxa : η x = η a := by
        rcases hxAB with hx' | hx'
        · exact hηA x hx'
        · exact (hηB x hx').trans heq
      rw [hxa] at hxi
      exact units_ne_neg_self _ hxi
    refine ⟨η a, fun x hx => ?_⟩
    rw [hAB] at hx
    rcases hx with hx | hx
    · show η x = η a * sideLabel A x
      rw [hηA x hx, hη₀A x hx, mul_one]
    · show η x = η a * sideLabel A x
      rw [hηB x hx, hne, hη₀B x hx, mul_neg, mul_one]

/-- Off a closed cut a constant is a sheet labelling. -/
theorem isSheetLabelling_const (hC : IsClosed C) (i : ℤˣ) :
    IsSheetLabelling C Cᶜ fun _ => i :=
  ⟨hC.isOpen_compl, fun _ _ => Eventually.of_forall fun _ => rfl,
    fun _ hc _ => absurd hc.2 hc.1⟩

/-- Every point has a sheet labelling near it, and the germ of any other is that one or its
negative. -/
theorem exists_labelling (hC : IsClosed C) (hC2 : HasTwoSides C) (s : S) :
    ∃ U η₀, IsSheetLabelling C U η₀ ∧ s ∈ U := by
  by_cases hs : s ∈ C
  · obtain ⟨U, -, hsU, η₀, h, -⟩ := exists_standard hC2 hs univ_mem
    exact ⟨U, η₀, h, hsU⟩
  · exact ⟨Cᶜ, fun _ => 1, isSheetLabelling_const hC 1, hs⟩

/-- Two sheet labellings near a point differ by a sign near it. -/
theorem exists_sign (hC2 : HasTwoSides C) (h : IsSheetLabelling C U η)
    (h' : IsSheetLabelling C V η') {s : S} (hsU : s ∈ U) (hsV : s ∈ V) :
    ∃ i : ℤˣ, η' =ᶠ[𝓝[Cᶜ] s] fun x => i * η x := by
  by_cases hs : s ∈ C
  · obtain ⟨W, hW, hsW, η₀, hη₀, hst⟩ :=
      exists_standard hC2 hs (inter_mem (h.isOpen.mem_nhds hsU) (h'.isOpen.mem_nhds hsV))
    obtain ⟨a, ha⟩ := hst U η h fun x hx => (hW hx).1
    obtain ⟨b, hb⟩ := hst V η' h' fun x hx => (hW hx).2
    refine ⟨b * a, ?_⟩
    filter_upwards [inter_mem_nhdsWithin Cᶜ (hη₀.isOpen.mem_nhds hsW)] with x hx
    rw [hb ⟨hx.2, hx.1⟩, ha ⟨hx.2, hx.1⟩, mul_assoc b a, ← mul_assoc a a, units_int_mul_self,
      one_mul]
  · refine ⟨η' s * η s, ?_⟩
    filter_upwards [h.eventually_eq s ⟨hsU, hs⟩, h'.eventually_eq s ⟨hsV, hs⟩] with x hx hx'
    rw [hx, hx', mul_assoc, units_int_mul_self, mul_one]

/-- Near every point there are points off the cut. -/
theorem nhdsWithin_compl_neBot (hC2 : HasTwoSides C) (s : S) : (𝓝[Cᶜ] s).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  by_cases hs : s ∈ C
  · obtain ⟨U, -, -, hsU, A, B, -, -, -, -, -, hAB, hcl⟩ := hC2 s hs univ univ_mem
    refine closure_mono (fun x hx => ?_) (hcl ⟨hsU, hs⟩).1
    exact (show x ∈ U \ C from hAB ▸ Or.inl hx).2
  · exact subset_closure hs

/-- Labellings with different signs have different germs. -/
theorem eq_of_germ_eq (hC2 : HasTwoSides C) (η : S → ℤˣ) {s : S} {i j : ℤˣ}
    (h : (↑(fun x => i * η x) : Germ (𝓝[Cᶜ] s) ℤˣ) = ↑(fun x => j * η x)) : i = j := by
  have := nhdsWithin_compl_neBot hC2 s
  obtain ⟨x, hx⟩ := (Germ.coe_eq.1 h).exists
  exact mul_right_cancel hx

/-- The point over `s` given by a sheet labelling near `s`. -/
def ofLabelling (h : IsSheetLabelling C U η) {s : S} (hs : s ∈ U) : RegluedCover C :=
  ⟨s, ↑η, U, η, h, hs, rfl⟩

/-- A point of the cover is determined by the point under it and its germ. -/
theorem eq_ofLabelling (h : IsSheetLabelling C U η) {y : RegluedCover C} (hy : y.1 ∈ U)
    (hg : ↑η = y.2.1) : y = ofLabelling h hy := by
  obtain ⟨s, g, hgs⟩ := y
  exact congrArg (Sigma.mk s) (Subtype.ext hg.symm)

/-- The set of points at which two functions agree near the point, off the cut, is open. -/
theorem isOpen_setOf_germ_eq (η η' : S → ℤˣ) :
    IsOpen {s | (↑η : Germ (𝓝[Cᶜ] s) ℤˣ) = ↑η'} := by
  simp only [Germ.coe_eq, EventuallyEq, eventually_nhdsWithin_iff]
  exact isOpen_setOfPred_eventually_nhds

/-- Over the domain of a sheet labelling the cover is two copies of the domain, one for each
sign. -/
noncomputable def trivialization (hC2 : HasTwoSides C) (h : IsSheetLabelling C U η) :
    proj C ⁻¹' U ≃ₜ U × ℤˣ where
  toFun y := (⟨y.1.1, y.2⟩, (existsUnique_sign hC2 h y).choose)
  invFun z := ⟨ofLabelling (h.mul z.2) z.1.2, z.1.2⟩
  left_inv y := Subtype.ext
    (eq_ofLabelling (h.mul _) y.2 (existsUnique_sign hC2 h y).choose_spec.1).symm
  right_inv z := Prod.ext rfl ((existsUnique_sign hC2 h _).choose_spec.2 z.2 rfl).symm
  continuous_toFun := by
    refine Continuous.prodMk
      (Continuous.subtype_mk ((proj C).continuous.comp continuous_subtype_val) _) ?_
    refine continuous_discrete_rng.2 fun i => ?_
    convert (isOpen_sheetSet (h.mul i)).preimage continuous_subtype_val using 1
    ext y
    refine ⟨?_, fun hy => ((existsUnique_sign hC2 h y).choose_spec.2 i hy.2).symm⟩
    rintro rfl
    exact ⟨y.2, (existsUnique_sign hC2 h y).choose_spec.1⟩
  continuous_invFun := by
    refine continuous_induced_rng.2 (continuous_generateFrom_iff.2 ?_)
    rintro _ ⟨V, η', h', rfl⟩
    rw [isOpen_prod_iff]
    rintro ⟨s, hsU⟩ i ⟨hsV, hg⟩
    exact ⟨Subtype.val ⁻¹' (V ∩ {t | (↑η' : Germ (𝓝[Cᶜ] t) ℤˣ) = ↑(fun x => i * η x)}), {i},
      (h'.isOpen.inter (isOpen_setOf_germ_eq _ _)).preimage continuous_subtype_val,
      isOpen_discrete _, ⟨hsV, hg⟩, rfl, fun z hz => by
        obtain ⟨⟨t, htU⟩, k⟩ := z
        obtain ⟨⟨htV, hg'⟩, hk⟩ := hz
        obtain rfl : k = i := hk
        exact ⟨htV, hg'⟩⟩
where
  /-- A point over the domain lies on exactly one of the two sheets. -/
  existsUnique_sign (hC2 : HasTwoSides C) (h : IsSheetLabelling C U η) (y : proj C ⁻¹' U) :
      ∃! i : ℤˣ, ↑(fun x => i * η x) = y.1.2.1 := by
    obtain ⟨V, η', h', hyV, hg⟩ := y.1.2.2
    obtain ⟨i, hi⟩ := exists_sign hC2 h h' y.2 hyV
    have hi' : ↑(fun x => i * η x) = y.1.2.1 := (Germ.coe_eq.2 hi).symm.trans hg
    exact ⟨i, hi', fun j hj => eq_of_germ_eq hC2 η (hj.trans hi'.symm)⟩

/-- The label of a point given by a labelling is the value of the labelling. -/
theorem sheet_ofLabelling (h : IsSheetLabelling C U η) {s : S} (hs : s ∈ U) (hsC : s ∈ Cᶜ) :
    sheet C ⟨ofLabelling h hs, hsC⟩ = η s :=
  rfl

/-- The label of a point is the value of every labelling whose germ it carries. -/
theorem sheet_eq (_h : IsSheetLabelling C U η) (y : proj C ⁻¹' Cᶜ) (hy : y.1.1 ∈ U)
    (hg : ↑η = y.1.2.1) : sheet C y = η y.1.1 := by
  obtain ⟨⟨s, ⟨g, hgs⟩⟩, hsC⟩ := y
  obtain rfl : ↑η = g := hg
  rfl

/-- The cover of sheet labellings is the double cover cut along `C` and reglued with the sheets
exchanged, when `C` is closed and has two sides. -/
theorem isRegluedDoubleCover (hC : IsClosed C) (hC2 : HasTwoSides C) :
    IsRegluedDoubleCover C (proj C) (sheet C) := by
  refine ⟨fun s => ?_, fun s => ?_, IsLocallyConstant.iff_eventually_eq _ |>.2 fun y => ?_,
    fun y y' hp hsh => ?_, fun y hy i => ?_⟩
  · obtain ⟨U, η₀, h, hs⟩ := exists_labelling hC hC2 s
    exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := ℤˣ)
      ⟨inferInstance, U, hs, h.isOpen, h.isOpen.preimage (proj C).continuous,
        trivialization hC2 h, fun _ => rfl⟩
  · obtain ⟨U, η₀, h, hs⟩ := exists_labelling hC hC2 s
    have e : IsEvenlyCovered (proj C) s ℤˣ :=
      ⟨inferInstance, U, hs, h.isOpen, h.isOpen.preimage (proj C).continuous,
        trivialization hC2 h, fun _ => rfl⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr e.fiberHomeomorph.toEquiv,
      Nat.card_eq_fintype_card]
    rfl
  · obtain ⟨U, η, h, hyU, hg⟩ := y.1.2.2
    obtain ⟨W, hWη, hW, hsW⟩ :=
      eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (h.eventually_eq y.1.1 ⟨hyU, y.2⟩))
    refine Filter.mem_of_superset
      (((isOpen_sheetSet (h.inter hW)).preimage continuous_subtype_val).mem_nhds
        ⟨⟨hyU, hsW⟩, hg⟩) fun z hz => ?_
    show sheet C z = sheet C y
    rw [sheet_eq h z hz.1.1 hz.2, sheet_eq h y hyU hg]
    exact hWη _ hz.1.2 z.2
  · obtain ⟨U, η, h, hyU, hg⟩ := y.1.2.2
    obtain ⟨V, η', h', hyV, hg'⟩ := y'.1.2.2
    obtain ⟨⟨s, g, hgs⟩, hsC⟩ := y
    obtain ⟨⟨s', g', hgs'⟩, hsC'⟩ := y'
    obtain rfl : s = s' := hp
    obtain rfl : ↑η = g := hg
    obtain rfl : ↑η' = g' := hg'
    refine Subtype.ext (congrArg (Sigma.mk s) (Subtype.ext (Germ.coe_eq.2 ?_)))
    filter_upwards [h.eventually_eq s ⟨hyU, hsC⟩, h'.eventually_eq s ⟨hyV, hsC⟩] with x hx hx'
    rw [hx, hx']
    exact hsh
  · obtain ⟨U, η, h, hyU, hg⟩ := y.2.2
    refine mem_closure_iff.2 fun O hO hyO => ?_
    obtain ⟨T, hT, hyT, hTO⟩ : ∃ T, IsOpen T ∧ y.1 ∈ T ∧
        ∀ z : RegluedCover C, z.1 ∈ T → ∀ hz : z.1 ∈ U, ↑η = z.2.1 → z ∈ O := by
      have hc : Continuous fun t : U => ofLabelling h t.2 :=
        continuous_generateFrom_iff.2 fun _ ⟨V, η', h', hTe⟩ => by
          subst hTe
          exact (h'.isOpen.inter (isOpen_setOf_germ_eq η' η)).preimage continuous_subtype_val
      obtain ⟨T, hT, hTe⟩ := isOpen_induced_iff.1 (hO.preimage hc)
      have hmem : ∀ t : U, t.1 ∈ T ↔ ofLabelling h t.2 ∈ O := fun t =>
        Set.ext_iff.1 hTe t
      refine ⟨T, hT, (hmem ⟨y.1, hyU⟩).2 (eq_ofLabelling h hyU hg ▸ hyO), fun z hzT hzU hzg => ?_⟩
      rw [eq_ofLabelling h hzU hzg]
      exact (hmem ⟨z.1, hzU⟩).1 hzT
    obtain ⟨x, hxT, ⟨hxU, hxC⟩, hxi⟩ := mem_closure_iff.1 (h.mem_closure y.1 ⟨hyU, hy⟩ i) T hT hyT
    exact ⟨ofLabelling h hxU, hTO _ hxT hxU rfl, ⟨ofLabelling h hxU, hxC⟩, hxi, rfl⟩

end RegluedCover

end SingularInstanton
