/-
Sheets of double covers which are given by signs between nearby points.
-/
import Canon.Lemmas.GaugeAnalysis.Irreducible.LocalCocycle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves

/-!
# Sheets of double covers

A double cover is given by signs `ε x y` which compare its sheets over two nearby points, where the
sheets over each point are numbered in any way.  A sheet over a set is a choice of signs `s x`.
Over simply connected sets there are sheets, and two of them differ by a locally constant sign.

## Main definitions

* `FurtherProofs.InstantonKnot.Official.IsDoubleCover ε T`: double covers.
* `FurtherProofs.InstantonKnot.Official.IsSheet ε T s`: sheets.
* `FurtherProofs.InstantonKnot.Official.IsBranched ε δ`: double covers branched along a set.

## Main results

* `FurtherProofs.InstantonKnot.Official.IsDoubleCover.exists_isSheet`: sheets over simply
  connected sets.
* `FurtherProofs.InstantonKnot.Official.exists_isBranched`: the cover of a curve that bounds
  modulo two.
-/

open Set Filter Topology FloerAnalysis

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {M : Type*} [TopologicalSpace M] {ε : M → M → ℤˣ} {S T : Set M} {s s' : M → ℤˣ} {x : M}

/-- The signs `ε` compare the sheets of a double cover of `T` over two nearby points. -/
def IsDoubleCover (ε : M → M → ℤˣ) (T : Set M) : Prop :=
  ∀ z ∈ T, ∃ N ∈ 𝓝 z, ∀ x ∈ N, ∀ y ∈ N, ∀ t ∈ N, ε x y * ε y t = ε x t

/-- The signs `s` are a sheet of the double cover over `T`. -/
def IsSheet (ε : M → M → ℤˣ) (T : Set M) (s : M → ℤˣ) : Prop :=
  ∀ z ∈ T, ∃ N ∈ 𝓝 z, ∀ x ∈ N, ∀ y ∈ N, ε x y = s x * s y

/-- The double cover `ε` off the closed set `δ` has no sheet all round a point of `δ`. -/
structure IsBranched (ε : M → M → ℤˣ) (δ : Set M) : Prop where
  isClosed : IsClosed δ
  isDoubleCover : IsDoubleCover ε δᶜ
  not_isSheet : ∀ z ∈ δ, ∀ N ∈ 𝓝 z, ∀ s, ¬ IsSheet ε (N \ δ) s

theorem IsDoubleCover.mono (h : IsDoubleCover ε T) (hS : S ⊆ T) : IsDoubleCover ε S :=
  fun z hz => h z (hS hz)

theorem IsSheet.mono (h : IsSheet ε T s) (hS : S ⊆ T) : IsSheet ε S s := fun z hz => h z (hS hz)

/-- Each point has a neighbourhood with a sheet. -/
theorem IsDoubleCover.exists_isSheet_nhds (h : IsDoubleCover ε T) (hx : x ∈ T) :
    ∃ N, IsOpen N ∧ x ∈ N ∧ ∃ s, IsSheet ε N s := by
  obtain ⟨N, hN, h1⟩ := h x hx
  obtain ⟨U, hUN, hU, hxU⟩ := mem_nhds_iff.1 hN
  refine ⟨U, hU, hxU, ε x, fun z hz => ⟨U, hU.mem_nhds hz, fun a ha b hb => ?_⟩⟩
  rw [← h1 x (hUN hxU) a (hUN ha) b (hUN hb), ← mul_assoc, Int.units_mul_self, one_mul]

/-- Two sheets differ by a locally constant sign. -/
theorem IsSheet.eventually_mul_eq (h : IsSheet ε T s) (h' : IsSheet ε T s') (hx : x ∈ T) :
    ∀ᶠ y in 𝓝 x, s y * s' y = s x * s' x := by
  obtain ⟨N, hN, h1⟩ := h x hx
  obtain ⟨N', hN', h2⟩ := h' x hx
  filter_upwards [hN, hN'] with y hy hy'
  have h3 := (h1 y hy x (mem_of_mem_nhds hN)).symm.trans (h2 y hy' x (mem_of_mem_nhds hN'))
  calc s y * s' y = s y * s x * (s x * s' y) := by
        rw [mul_assoc, ← mul_assoc (s x), Int.units_mul_self, one_mul]
    _ = s x * s' x := by
        rw [h3, mul_comm (s' y), mul_comm (s x) (s' y), mul_assoc, ← mul_assoc (s' y),
          Int.units_mul_self, one_mul, mul_comm]

/-- Sheets which agree where both are given are glued. -/
theorem IsSheet.of_local (h : ∀ x ∈ T, ∃ N, IsOpen N ∧ x ∈ N ∧ ∃ s', IsSheet ε N s' ∧ EqOn s s' N) :
    IsSheet ε T s := fun x hx => by
  obtain ⟨N, hN, hxN, s', hs', e⟩ := h x hx
  obtain ⟨U, hU, h1⟩ := hs' x hxN
  exact ⟨U ∩ N, inter_mem hU (hN.mem_nhds hxN), fun a ha b hb => by
    rw [e ha.2, e hb.2, h1 a ha.1 b hb.1]⟩

/-- A sheet with its number changed is one. -/
theorem IsSheet.mul_const (h : IsSheet ε T s) (u : ℤˣ) : IsSheet ε T fun x => s x * u :=
  fun x hx => by
    obtain ⟨N, hN, h1⟩ := h x hx
    exact ⟨N, hN, fun a ha b hb => by
      rw [h1 a ha b hb, mul_mul_mul_comm, Int.units_mul_self, mul_one]⟩

/-- **Sheets over simply connected sets.** -/
theorem IsDoubleCover.exists_isSheet (h : IsDoubleCover ε T) (hT : IsOpen T)
    [SimplyConnectedSpace T] [LocallyPathConnectedSpace T] : ∃ s, IsSheet ε T s := by
  classical
  choose N hN h1 using fun a : T => h a a.2
  let V (a : T) : Set T := (↑) ⁻¹' interior (N a)
  have hV (a : T) : IsOpen (V a) := isOpen_interior.preimage continuous_subtype_val
  have hVa (a : T) : a ∈ V a := mem_interior_iff_mem_nhds.2 (hN a)
  have hmem {a z : T} (hz : z ∈ V a) : (z : M) ∈ N a := interior_subset hz
  have h2 {a z y : T} (hz : z ∈ V a) (hy : y ∈ V a) : ε a y = ε a z * ε z y :=
    (h1 a a (mem_of_mem_nhds (hN a)) z (hmem hz) y (hmem hy)).symm
  obtain ⟨Θ, χ, hΘ, hχ, hpot⟩ := GaugeAnalysis.exists_pathInvariant_of_cocycle (V := V)
    (g := fun a b z => Additive.ofMul (ε a z * ε b z)) hV (fun z => ⟨z, hVa z⟩)
    (fun a b => (IsLocallyConstant.iff_exists_open _).2 fun z => ⟨univ, isOpen_univ, trivial,
      fun y _ => by
        show Additive.ofMul (ε a y * ε b y) = Additive.ofMul (ε a z * ε b z)
        rw [h2 z.2.1 y.2.1, h2 z.2.2 y.2.2, mul_mul_mul_comm, Int.units_mul_self, mul_one]⟩)
    fun a b c z _ => by
      show Additive.ofMul (ε b z * ε c z * (ε a z * ε b z)) = Additive.ofMul (ε a z * ε c z)
      rw [mul_comm, mul_assoc, ← mul_assoc (ε b z), Int.units_mul_self, one_mul]
  obtain ⟨o⟩ := (inferInstance : Nonempty T)
  let F (z : T) : Additive ℤˣ := Θ (PathConnectedSpace.somePath o z)
  let s (x : M) : ℤˣ := if hx : x ∈ T then ε x x * (χ ⟨x, hx⟩ ⟨x, hx⟩ - F ⟨x, hx⟩).toMul else 1
  have hs (a z : T) (hz : z ∈ V a) : s z = ε a z * (χ a z - F z).toMul := by
    have h3 := hχ a z z ⟨hz, hVa z⟩
    simp only [s, dif_pos z.2]
    rw [show χ ⟨(z : M), z.2⟩ ⟨(z : M), z.2⟩ = χ a z + Additive.ofMul (ε z z * ε a z) from h3,
      add_sub_right_comm, toMul_add, toMul_ofMul, mul_comm _ (ε z z * ε a z), ← mul_assoc,
      ← mul_assoc, Int.units_mul_self, one_mul]
  refine ⟨s, fun x hx => ?_⟩
  obtain ⟨W, ⟨hW, hWp⟩, hWV⟩ := (path_connected_basis (⟨x, hx⟩ : T)).mem_iff.1
    ((hV ⟨x, hx⟩).mem_nhds (hVa ⟨x, hx⟩))
  refine ⟨(↑) '' W, hT.isOpenEmbedding_subtypeVal.image_mem_nhds.2 hW, ?_⟩
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
  obtain ⟨γ, hγ⟩ := hWp.joinedIn _ hy _ hz
  have e1 := hpot ⟨x, hx⟩ _ _ γ fun t => hWV (hγ t)
  have e2 : F z = F y + Θ γ := by
    rw [← hΘ.trans]
    exact hΘ.homotopic (SimplyConnectedSpace.paths_homotopic _ _)
  have e3 : χ ⟨x, hx⟩ z - F z = χ ⟨x, hx⟩ y - F y := by
    rw [e2, e1]
    abel
  rw [hs _ y (hWV hy), hs _ z (hWV hz), e3, mul_mul_mul_comm, Int.units_mul_self, mul_one,
    h2 (hWV hy) (hWV hz), ← mul_assoc, Int.units_mul_self, one_mul]

/-- **The double cover of a set which bounds modulo two.** -/
theorem exists_isBranched {δ : Set M} (h : BoundsModTwo δ) : ∃ ε, IsBranched ε δ := by
  obtain ⟨ε, h1, h2⟩ := h
  refine ⟨ε, isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_), h1,
    fun z hz N hN s hs => h2 z hz N hN ⟨s, hs⟩⟩
  obtain ⟨N, hN, hxN, s, hs⟩ := IsDoubleCover.exists_isSheet_nhds (ε := ε) (T := δᶜ) h1 hz
  filter_upwards [hN.mem_nhds hxN] with y hy hyδ
  exact h2 y hyδ N (hN.mem_nhds hy) ⟨s, hs.mono sdiff_subset⟩

/-- The trivial double cover. -/
theorem isBranched_one : IsBranched (fun _ _ => 1) (∅ : Set M) :=
  ⟨isClosed_empty, fun _ _ => ⟨univ, Filter.univ_mem, fun _ _ _ _ _ _ => one_mul 1⟩,
    fun _ hz => absurd hz (notMem_empty _)⟩

end FurtherProofs.InstantonKnot.Official
