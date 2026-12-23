/-
Visible fibres of maps to the circle that agree next to the fibre.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Roots
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Visible

/-!
# The map next to the fibre

Whether a fibre is visible only depends on the map next to it.

## Main results

* `FurtherProofs.PropertyP.HoledCylinder.IsIn.comp`: the cylinders in a cylinder with holes.
* `FurtherProofs.PropertyP.IsStack.exists_map`: cylinders with a hole along the same fibre.
* `FurtherProofs.PropertyP.IsStack.number_congr`: insertions along homotopic maps.
* `FurtherProofs.PropertyP.IsVisible.congr`
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology
open Set Manifold Module TopologicalSpace Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Root

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {E E' : N → ℂ}

/-- The functions of two holes along the same fibre differ by a square. -/
theorem exists_root_stackHole (hE : IsCircleMap E) (hE' : IsCircleMap E')
    (h1 : ∀ x, E' x = 1 → E x = 1) (h2 : ∀ x, E x = 1 → E' =ᶠ[𝓝 x] E) :
    ∃ r : ℝ × N → ℂ, ContinuousOn r {p | stackHole [(0, E)] p ≠ 0} ∧
      ∀ p, stackHole [(0, E)] p ≠ 0 → stackHole [(0, E')] p ≠ 0 ∧
        stackHole [(0, E')] p = r p ^ 2 * stackHole [(0, E)] p := by
  obtain ⟨f, hf, hf1, hf2⟩ := hE.exists_path hE' h1 h2
  let U : Opens (ℝ × N) := ⟨{p | stackHole [(0, E)] p ≠ 0}, isOpen_ne.preimage
    (contMDiff_stackHole (L := [(0, E)]) (by simpa using hE)).continuous⟩
  let K : ℝ × U → ℂ := fun q =>
    (1 - q.2.1.1 : ℂ) - (1 + q.2.1.1) *
      (E q.2.1.2 * Complex.exp ((q.1 * f q.2.1.2 : ℝ) * Complex.I))
  have hK : Continuous K := by
    have := hE.contMDiff.continuous
    have := hf.continuous
    fun_prop
  have h3 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, K (s, p) ≠ 0 := fun s hs p h0 => by
    have h4 : ‖E p.1.2 * Complex.exp ((s * f p.1.2 : ℝ) * Complex.I)‖ = 1 := by
      rw [norm_mul, hE.norm_eq_one, Complex.norm_exp_ofReal_mul_I, one_mul]
    have h5 : p.1.1 = 0 := eq_of_hole_eq_zero (c := 0) h4 (by simpa [K] using h0)
    refine p.2 ?_
    have h6 := hf2 s hs p.1.2 (by
      simp only [K, h5, Complex.ofReal_zero] at h0
      linear_combination -h0)
    simp [stackHole, h5, h6]
  obtain ⟨r, hr, hr1, -⟩ := exists_sq_mul_eq (I := 𝓘(ℝ).prod (𝓡 3)) (K := K)
    (F := fun p : U => stackHole [(0, E)] p.1) (G := fun p : U => stackHole [(0, E')] p.1)
    hK.continuousOn h3 (fun p => by simp [K, stackHole]) fun p => by simp [K, stackHole, hf1]
  have h5 : ∀ p : U, K (1, p) = stackHole [(0, E')] p.1 := fun p => by simp [K, stackHole, hf1]
  have h4 : ∀ p : U, Function.extend Subtype.val r 0 p.1 = r p := fun p =>
    Subtype.val_injective.extend_apply r 0 p
  refine ⟨Function.extend Subtype.val r 0, continuousOn_iff_continuous_domRestrict.2
    (hr.congr fun p => (h4 p).symm), fun p hp => ⟨?_, ?_⟩⟩
  · rw [← h5 ⟨p, hp⟩]
    exact h3 1 (right_mem_Icc.2 zero_le_one) _
  · rw [h4 ⟨p, hp⟩, hr1 ⟨p, hp⟩]

end Root

/-- The extension of a function along a composition. -/
theorem extend_comp_of_surjective {α β γ δ : Type*} {m : α → β} {j : β → γ} {u : α → δ}
    {u' : β → δ} {v : γ → δ} (hj : Function.Injective j) (hjm : Function.Injective (j ∘ m))
    (hm : Function.Surjective m) (h : ∀ x, u' (m x) = u x) :
    Function.extend (j ∘ m) u v = Function.extend j u' v := funext fun y => by
  by_cases hy : ∃ x, j x = y
  · obtain ⟨x, rfl⟩ := hy
    obtain ⟨x, rfl⟩ := hm x
    rw [hj.extend_apply, h]
    exact hjm.extend_apply _ _ x
  · rw [Function.extend_apply' _ _ _ hy]
    exact Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hy ⟨m x, hx⟩

/-- Slabs with the same region and time are equal. -/
theorem Slab.ext {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q} {S S' : Slab X}
    (h1 : S.region = S'.region) (h2 : S.time = S'.time) : S = S' := by
  cases S
  cases S'
  simp only at h1 h2
  subst h1 h2
  rfl

/-- The surfaces of equal maps on equal slabs. -/
private theorem places_eq {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q} {S S' : Slab X}
    (h : S = S') {ι : Type*} {E : ι → S.angles} {E' : ι → S'.angles}
    (hE : ∀ i, (E i : X → ℂ) = E' i) (k : ℕ) (w : List ι) :
    S.places k (w.map E) = S'.places k (w.map E') := by
  subst h
  rw [show E = E' from funext fun i => Subtype.ext (hE i)]

/-- **Smaller cylinders with holes.**  A twisted space also contains the parts of a cylinder with
holes. -/
theorem HoledCylinder.IsIn.comp {C C' : HoledCylinder} {v : C → ℍ[ℝ]} {v' : C' → ℍ[ℝ]}
    {X : TwistedSpace} {j : C'.piece → X.toPiece} (hj : C'.IsIn v' X j) {m : C.piece → C'.piece}
    (hm : Piece.IsPart m)
    (h : Piece.CarriesField m (fun x => v (C.base x).2) fun x => v' (C'.base x).2) :
    C.IsIn v X (j ∘ m) :=
  ⟨hj.isPart.comp hm, hj.carriesField.comp h hj.isPart hm⟩

section Stack

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {a b E E' : N → ℂ}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}

/-- Two cylinders with a hole along the same fibre. -/
theorem IsStack.exists_map (H : IsStack a b [(0, E)]) (H' : IsStack a b [(0, E')])
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (h1 : ∀ x, E' x = 1 → E x = 1) (h2 : ∀ x, E x = 1 → E' =ᶠ[𝓝 x] E) :
    ∃ m : (H.cylinder hf).piece → (H'.cylinder hf).piece, Function.Surjective m ∧
      (∀ x, (H'.cylinder hf).base (m x) = (H.cylinder hf).base x) ∧
      ∀ (v : N → ℍ[ℝ]) (X : TwistedSpace) (j : (H'.cylinder hf).piece → X.toPiece),
        (H'.cylinder hf).IsIn v X j → (H.cylinder hf).IsIn v X (j ∘ m) := by
  obtain ⟨r, hr, hr1⟩ := exists_root_stackHole (H.hole _ List.mem_cons_self).2
    (H'.hole _ List.mem_cons_self).2 h1 h2
  let C := H.cylinder hf
  let C' := H'.cylinder hf
  let g : ℝ × C → ℝ × C' := fun p => p
  let s : Fin 2 → ℝ × C → ℂ := ![r, fun _ => 1]
  have hg : MapsTo g C.part C'.part := fun p hp => ⟨hp.1, (hr1 p hp.2).1⟩
  have hs : ∀ i, ∀ p ∈ C.part, C'.label i (g p) = s i p ^ 2 * C.label i p := by
    refine Fin.forall_fin_two.2 ⟨fun p hp => ?_, fun p hp => ?_⟩
    · show a p.2 * stackHole [(0, E')] p = r p ^ 2 * (a p.2 * stackHole [(0, E)] p)
      rw [(hr1 p hp.2).2]
      ring
    · show b p.2 = 1 ^ 2 * b p.2
      rw [one_pow, one_mul]
  have hsc : ∀ i, ContinuousOn (s i) C.part :=
    Fin.forall_fin_two.2 ⟨hr.mono fun p hp => hp.2, continuousOn_const⟩
  have hgs : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) ∞ g C.part := contMDiffOn_id
  have hgd : ∀ (i : Fin 4), ∀ p ∈ C.part, mfderiv (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) g p
      (InstantonFloer.cylinderFrame C.frame i p) =
        InstantonFloer.cylinderFrame C'.frame i (g p) := fun i p _ =>
    DFunLike.congr_fun (mfderiv_id (I := 𝓘(ℝ).prod (𝓡 3)) (M := ℝ × N) (x := p)) _
  let m : C.piece → C'.piece := IsLabelling.map C.isLabelling HoledCylinder.finrank_cylinder
    (InstantonFloer.isLocalFrameOn_cylinderFrame C.isLocalFrameOn)
    C'.isLabelling HoledCylinder.finrank_cylinder
    (InstantonFloer.isLocalFrameOn_cylinderFrame C'.isLocalFrameOn) hg hs
  have hbase : ∀ x, C'.base (m x) = g (C.base x) := IsLabelling.base_map hg hs
  have hm : Piece.IsPart m := IsLabelling.isPart_map hg hs hgs hsc (fun _ _ _ _ h => h)
    fun p hp => ⟨1, by simp, fun i => by
      rw [hgd i p hp]
      simp [Matrix.one_apply]⟩
  have hm' (v : N → ℍ[ℝ]) :
      Piece.CarriesField m (fun x => v (C.base x).2) fun x => v (C'.base x).2 :=
    IsLabelling.carriesField_map hg hs hgs hsc (u := fun _ => 1) (v := fun _ => 1)
      (P := fun _ => 1) contMDiffOn_const contMDiffOn_const (fun _ _ => contMDiffOn_const)
      (fun _ _ => norm_one) (fun _ _ => norm_one) (fun _ _ _ => by simp) (fun _ _ => rfl)
      (fun i p hp => by
        rw [hgd i p hp]
        simp [Matrix.one_apply]) (s := fun p => v p.2) (s' := fun p => v p.2) fun p _ => by simp [g]
  refine ⟨m, fun y => ?_, hbase, fun v X j hj => hj.comp hm (hm' v)⟩
  have h3 := HoledCylinder.base_mem y
  refine (IsLabelling.range_map hg hs).symm.subset ⟨C'.base y, ⟨h3.1, fun h0 => h3.2 ?_⟩, rfl⟩
  obtain ⟨h4, h5⟩ : (C'.base y).1 = 0 ∧ E (C'.base y).2 = 1 := by
    have h4 : (1 - ((C'.base y).1 - (0 : ℝ)) : ℂ) - (1 + ((C'.base y).1 - (0 : ℝ))) *
        E (C'.base y).2 = 0 := by
      have h5 : stackHole [(0, E)] (C'.base y) = 0 := h0
      simpa [stackHole] using h5
    have h5 := eq_of_hole_eq_zero ((H.hole _ List.mem_cons_self).2.norm_eq_one _) h4
    refine ⟨h5, ?_⟩
    rw [h5] at h4
    linear_combination -h4
  show stackHole [(0, E')] (C'.base y) = 0
  simp [stackHole, h4, (h2 _ h5).self_of_nhds.trans h5]

/-- The number with insertions before the hole does not change. -/
theorem IsStack.number_comp {a' b' : N → ℂ} {L L' : List (ℝ × (N → ℂ))} (H : IsStack a b L)
    (H' : IsStack a' b' L') {f' : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hf' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f' univ)
    {m : (H.cylinder hf).piece → (H'.cylinder hf').piece} (hm : Function.Surjective m)
    (hbase : ∀ x, (H'.cylinder hf').base (m x) = (H.cylinder hf).base x) {n : Counting}
    {v v' : N → ℍ[ℝ]} {X : TwistedSpace} {j : (H'.cylinder hf').piece → X.toPiece}
    (hj : (H'.cylinder hf').IsIn v' X j)
    (hjm : (H.cylinder hf).IsIn v X (j ∘ m)) (l : List (Place X.toPiece))
    (w : List {E : N → ℂ // IsCircleMap E}) :
    H.number hf n hjm l w = H'.number hf' n hj l w := by
  have hS : (H.slab hf).map hjm.isPart = (H'.slab hf').map hj.isPart := by
    refine Slab.ext (Subset.antisymm ?_ ?_) (extend_comp_of_surjective hj.isPart.injective
      hjm.isPart.injective hm fun x => congrArg (fun p : ℝ × N => (p.1 - -1) / (0 - -1)) (hbase x))
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨m x, (congrArg (fun p : ℝ × N => p.1 ∈ Ioo (-1 : ℝ) 0) (hbase x)).mpr hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨x, rfl⟩ := hm x
      exact ⟨x, (congrArg (fun p : ℝ × N => p.1 ∈ Ioo (-1 : ℝ) 0) (hbase x)).mp hx, rfl⟩
  have hE : ∀ E, (H.angle hf hjm E : X.toPiece → ℂ) = H'.angle hf' hj E := fun E => by
    show Function.extend (j ∘ m) (fun x => E.1 ((H.cylinder hf).base x).2) 0 =
      Function.extend j (fun x => E.1 ((H'.cylinder hf').base x).2) 0
    exact extend_comp_of_surjective hj.isPart.injective hjm.isPart.injective hm
      fun x => congrArg (fun p : ℝ × N => E.1 p.2) (hbase x)
  exact congrArg (fun L => n X (L ++ l)) (places_eq hS hE 0 w)

/-- Homotopic maps give the same number. -/
theorem IsStack.number_congr {L : List (ℝ × (N → ℂ))} (H : IsStack a b L)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) {n : Counting}
    (hn : IsInvariant n) {v : N → ℍ[ℝ]} {X : TwistedSpace} (hX : X.IsConnected)
    {j : (H.cylinder hf).piece → X.toPiece} (hj : (H.cylinder hf).IsIn v X j)
    {l : List (Place X.toPiece)} (hl : IsSeparated l) (hlj : ∀ p ∈ l, Disjoint p.zeros (range j))
    {w w' : List {E : N → ℂ // IsCircleMap E}} (hw : List.Forall₂ (fun E E' => ∃ φ : N → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ ∧ ∀ x, E'.1 x = E.1 x * Complex.exp (φ x * Complex.I)) w w') :
    H.number hf n hj l w = H.number hf n hj l w' := by
  refine hn.places_congr hX (k := 0) ?_ hl fun p hp x hx hxS =>
    (disjoint_left.1 (hlj p hp) hx (image_subset_range _ _ hxS)).elim
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine hw.imp fun E E' h => ?_
  obtain ⟨φ, hφ, h⟩ := h
  let u : (H.cylinder hf).piece → ℝ := fun x => φ ((H.cylinder hf).base x).2
  have hu : ∀ x, Function.extend j u 0 (j x) = u x := hj.isPart.injective.extend_apply u 0
  have ha : ∀ (E : {E : N → ℂ // IsCircleMap E}) x, (H.angle hf hj E : X.toPiece → ℂ) (j x) =
      E.1 ((H.cylinder hf).base x).2 := fun E =>
    hj.isPart.injective.extend_apply (fun x => E.1 ((H.cylinder hf).base x).2) 0
  refine ⟨Function.extend j u 0, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ((hj.isPart.isLocalDiffeomorph x).contMDiffAt_comp_iff.1 ?_).contMDiffWithinAt
    rw [show Function.extend j u 0 ∘ j = u from funext hu]
    exact (hφ.comp (contMDiff_snd.comp HoledCylinder.contMDiff_base)) x
  · rintro g _ ⟨x, hx, rfl⟩
    rw [← hj.isPart.map_smul, hu, hu]
    exact congrArg (fun p : ℝ × N => φ p.2) (HoledCylinder.base_smul g x)
  · rintro _ ⟨x, hx, rfl⟩
    rw [hu]
    refine (ha E' x).trans ((h _).trans ?_)
    exact congrArg (· * _) (ha E x).symm

end Stack

/-- **Visible fibres only depend on the map next to the fibre.** -/
theorem IsVisible.congr {n : Counting} (hn : IsInvariant n) {α : ℝ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {a b E E' : N → ℂ} (hE : IsCircleMap E)
    (h1 : ∀ x, E' x = 1 → E x = 1) (h2 : ∀ x, E x = 1 → E' =ᶠ[𝓝 x] E)
    (h : IsVisible n α N a b E') : IsVisible n α N a b E := by
  obtain ⟨_, _, _, H', h⟩ := h
  have H : IsStack a b [(0, E)] := ⟨H'.left, H'.right, by simpa using hE⟩
  refine ⟨‹_›, ‹_›, ‹_›, H, fun f hf v hv => ?_⟩
  obtain ⟨X, j, hj, l, hX, hl, hlj, h⟩ := h f hf v ⟨hv.contMDiff, hv.mul_self, fun x hx => by
    rw [(h2 x (h1 x hx)).mfderiv_eq]
    exact hv.pos x (h1 x hx)⟩
  obtain ⟨m, hm, hbase, hmX⟩ := H.exists_map H' hf h1 h2
  have hlm : ∀ p ∈ l, Disjoint p.zeros (range (j ∘ m)) := fun p hp =>
    (hlj p hp).mono_right (range_comp_subset_range m j)
  refine ⟨X, j ∘ m, hmX v X j hj, l, hX, hl, hlm, ?_⟩
  have hE' := (H'.hole _ List.mem_cons_self).2
  obtain ⟨φ, hφ, h3⟩ := hE.exists_eq_mul_exp hE' h1 h2
  have h4 : {x | E x = 1} = {x | E' x = 1} :=
    ext fun x => ⟨fun h => (h2 x h).self_of_nhds.trans h, h1 x⟩
  have h5 : complexity E = complexity E' := by rw [complexity, h4, complexity]
  have h6 : ∀ k, H.number hf n (hmX v X j hj) l (List.replicate k ⟨E, hE⟩) =
      H'.number hf n hj l (List.replicate k ⟨E', hE'⟩) := fun k =>
    (H.number_congr hf hn hX (hmX v X j hj) hl hlm (List.forall₂_iff_get.2 ⟨by simp, fun i _ _ => by
      simpa using ⟨φ, hφ, h3⟩⟩)).trans (H.number_comp H' hf hf hm hbase hj _ l _)
  simpa only [h5, h6] using h

end FurtherProofs.PropertyP
