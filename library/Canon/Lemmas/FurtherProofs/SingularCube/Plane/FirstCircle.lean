/-
The birth and the death of the first circle.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.LocalTubes

/-!
# The first circle

Over the plane there are no circles, a circle is born and dies again.  The composite of the maps is
zero, and so is the composite of the birth with two tubes from the circle, since these maps have
degrees and the group of the link without the circle is infinite cyclic.

## Main result

* `FurtherProofs.SingularCube.PlaneTubes.death_birth`
-/

open Set Filter Function Manifold Metric Jordan
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

section Algebra

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- A grading of an infinite cyclic group has one part. -/
private theorem exists_eq_top (e : G ≃+ ℤ) {p : ZMod 4 → AddSubgroup G}
    (hp : ∀ {i j}, i ≠ j → Disjoint (p i) (p j)) (hp' : ⨆ i, p i = ⊤) :
    ∃ i, p i = ⊤ ∧ ∀ j ≠ i, p j = ⊥ := by
  obtain ⟨i, u, hu, hu0⟩ : ∃ i, ∃ u ∈ p i, u ≠ 0 := by
    by_contra! h
    have h1 : e.symm 1 ∈ ⨆ i, p i := hp' ▸ AddSubgroup.mem_top _
    rw [iSup_eq_bot.2 fun i => (AddSubgroup.eq_bot_iff_forall _).2 (h i)] at h1
    simpa using (AddSubgroup.mem_bot.1 h1)
  have h (j) (hj : j ≠ i) : p j = ⊥ := (AddSubgroup.eq_bot_iff_forall _).2 fun v hv => by
    have h1 : e u • v = e v • u := e.injective (by simp [mul_comm])
    have h2 := (hp hj).le_bot ⟨zsmul_mem hv (e u), h1 ▸ zsmul_mem hu (e v)⟩
    have h3 : e u * e v = 0 := by simpa using congrArg e (AddSubgroup.mem_bot.1 h2)
    simpa using (mul_eq_zero.1 h3).resolve_left (by simpa using hu0)
  refine ⟨i, top_unique (hp' ▸ iSup_le fun j => ?_), h⟩
  rcases eq_or_ne j i with rfl | hj
  exacts [le_rfl, (h j hj).le.trans bot_le]

/-- A map of a group of rank two which passes through an infinite cyclic group is not a multiple of
the identity, if it is not zero. -/
private theorem eq_zero_of_factor (e : G ≃+ ℤ) {ι : Type*} [DecidableEq ι] {c₁ c₂ : ι}
    (hc : c₁ ≠ c₂) (e' : H ≃+ (ι → ℤ)) {m : H →+ G} {m' : G →+ H} {n : ℤ}
    (h : ∀ v, m' (m v) = n • v) : n = 0 := by
  by_contra hn
  have h1 {v} (hv : m v = 0) : v = 0 := by
    have h2 := h v
    rw [hv, map_zero] at h2
    have h3 (i) : n * e' v i = 0 := by simpa using (congrFun (congrArg e' h2) i).symm
    exact e'.injective (funext fun i => by simpa using (mul_eq_zero.1 (h3 i)).resolve_left hn)
  let u (c : ι) : H := e'.symm (Pi.single c 1)
  have h2 : e (m (u c₂)) • u c₁ - e (m (u c₁)) • u c₂ = 0 := h1 (e.injective (by simp [mul_comm]))
  have h3 : e (m (u c₁)) = 0 := by simpa [u, hc.symm] using congrFun (congrArg e' h2) c₂
  have h4 : u c₁ = 0 := h1 (e.injective (by simpa using h3))
  simpa [u] using congrFun (congrArg e' h4) c₁

/-- **Births, deaths and tubes** have degrees, so some composites are zero. -/
private theorem eq_zero_and_eq_zero (e : G ≃+ ℤ) {ι : Type*} [DecidableEq ι] {c₁ c₂ : ι}
    (hc : c₁ ≠ c₂) (e' : H ≃+ (ι → ℤ)) {p : ZMod 4 → AddSubgroup G} {p' : ZMod 4 → AddSubgroup H}
    (hp : ∀ {i j}, i ≠ j → Disjoint (p i) (p j)) (hp' : ⨆ i, p i = ⊤)
    (hq : ∀ {i j}, i ≠ j → Disjoint (p' i) (p' j)) {b : G →+ H} {d : H →+ G} {k l : ZMod 4}
    (hb : ∀ i, ∀ a ∈ p i, b a ∈ p' (i + k)) (hd : ∀ i, ∀ v ∈ p' i, d v ∈ p (i + l))
    {t t' : H →+ H} (ht : (∀ i, ∀ v ∈ p' i, t v ∈ p' (i + 2)) ∨ ∃ n : ℤ, ∀ v, t v = n • v)
    (ht' : (∀ i, ∀ v ∈ p' i, t' v ∈ p' (i + 2)) ∨ ∃ n : ℤ, ∀ v, t' v = n • v)
    (hx : (∃ s : ℤˣ, ∀ a, d (t (b a)) = s • a) ∧ ∃ (m : H →+ G) (m' : G →+ H), ∀ v, t v = m' (m v))
    (hy : (∃ s : ℤˣ, ∀ a, d (t' (b a)) = s • a) ∧
      ∃ (m : H →+ G) (m' : G →+ H), ∀ v, t' v = m' (m v)) (a : G) :
    d (b a) = 0 ∧ t (t' (b a)) = 0 := by
  have h2 {t : H →+ H} (ht : (∀ i, ∀ v ∈ p' i, t v ∈ p' (i + 2)) ∨ ∃ n : ℤ, ∀ v, t v = n • v)
      (hx : (∃ s : ℤˣ, ∀ a, d (t (b a)) = s • a) ∧
        ∃ (m : H →+ G) (m' : G →+ H), ∀ v, t v = m' (m v)) (i) (v) (hv : v ∈ p' i) :
      t v ∈ p' (i + 2) := by
    refine ht.resolve_right (fun ⟨n, hn⟩ => ?_) i v hv
    obtain ⟨⟨s, hs⟩, m, m', hm⟩ := hx
    have h3 := eq_zero_of_factor e hc e' fun v => (hm v).symm.trans (hn v)
    have h4 := hs (e.symm 1)
    rw [hn, h3, zero_smul, map_zero, eq_comm, smul_eq_zero_iff_eq] at h4
    simpa using congrArg e h4
  have hxt := h2 ht hx
  have hyt := h2 ht' hy
  obtain ⟨i, hi, hi'⟩ := exists_eq_top e hp hp'
  obtain ⟨⟨s, hs⟩, m, m', hm⟩ := hx
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hb' : b a ∈ p' (i + k) := hb i a (hi ▸ AddSubgroup.mem_top a)
  have hsa : s • a ≠ 0 := by rwa [Ne, smul_eq_zero_iff_eq]
  have h3 : k + l = 2 := by
    have h4 : i + k + 2 + l = i := by_contra fun h4 => hsa (AddSubgroup.mem_bot.1
      ((hi' _ h4).le (hs a ▸ hd _ _ (hxt _ _ hb'))))
    have h5 : k + l + 2 = 0 := by linear_combination h4
    exact (eq_neg_of_add_eq_zero_left h5).trans (by decide)
  refine ⟨AddSubgroup.mem_bot.1 ((hi' (i + k + l) ?_).le (hd _ _ hb')), ?_⟩
  · rw [add_assoc, h3, Ne, add_eq_left]
    decide
  have h4 : e (m (b a)) ≠ 0 := fun h4 => hsa (by
    rw [← hs, hm, e.map_eq_zero_iff.1 h4, map_zero, map_zero])
  have h5 : e (m (b a)) • t (t' (b a)) = e (m (t' (b a))) • t (b a) := by
    have h6 : e (m (b a)) • m (t' (b a)) = e (m (t' (b a))) • m (b a) :=
      e.injective (by simp [mul_comm])
    rw [hm, hm, ← map_zsmul m', ← map_zsmul m', h6]
  have h6 : i + k + 2 + 2 ≠ i + k + 2 := by
    rw [Ne, add_eq_left]
    decide
  have h7 : e (m (b a)) • t (t' (b a)) = 0 := AddSubgroup.mem_bot.1 ((hq h6).le_bot
    ⟨zsmul_mem (hxt _ _ (hyt _ _ hb')) _, h5 ▸ zsmul_mem (hxt _ _ hb') _⟩)
  refine e'.injective (funext fun j => ?_)
  have h8 : e (m (b a)) * e' (t (t' (b a))) j = 0 := by simpa using congrFun (congrArg e' h7) j
  simpa using (mul_eq_zero.1 h8).resolve_left h4

end Algebra

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [T2Space Y] {U L₀ K : Set Y} {T : LinkGroups U L₀} {κ : ℂ × ℝ → Y} {o : ℂ → ℝ}
  {part : ∀ L, ZMod 4 → AddSubgroup (T.Group L)} {X : Type*} {V S : X → Set ℂ}

/-- **The first circle.** -/
theorem PlaneTubes.death_birth (𝒯 : PlaneTubes T part K κ V S)
    (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0) (hp : T.IsGrading part) {f : ℂ → ℝ} (hf : IsPicture o f)
    (h0 : ∀ D, ¬IsCircleOf (f ⁻¹' {0}) D) {C : Set ℂ} (hC : IsJordanCurve C)
    (hCf : Disjoint (cell C) (f ⁻¹' {0})) (h : AreInOrder o (f ⁻¹' {0}) (f ⁻¹' {0}) (f ⁻¹' {0} ∪ C))
    {b : T.Group (planeLink κ K (f ⁻¹' {0})) →+ T.Group (planeLink κ K (f ⁻¹' {0} ∪ C))}
    {d : T.Group (planeLink κ K (f ⁻¹' {0} ∪ C)) →+ T.Group (planeLink κ K (f ⁻¹' {0}))}
    (hb : T.IsGrowth κ _ _ b) (hd : T.IsGrowth κ _ _ d) {x y : X} (hx : S x ⊆ C)
    (hxV : (f ⁻¹' {0} ∪ C) ∩ V x = S x) (hy : S y ⊆ C) (hyV : (f ⁻¹' {0} ∪ C) ∩ V y = S y) (a) :
    d (b a) = 0 ∧ 𝒯.tube x _ (𝒯.tube y _ (b a)) = 0 := by
  classical
  have ht {x : X} (hx : S x ⊆ C) := 𝒯.exists_death_tube_birth (x := x) ho hC hCf h hb hd hx
  obtain ⟨f₀, f₁, g, -, -, hg, -, -, hgC, -⟩ := h
  obtain ⟨e⟩ := 𝒯.nonempty_equiv ho hf
  obtain ⟨e'⟩ := 𝒯.nonempty_equiv ho hg
  rw [hgC] at e'
  have hL := 𝒯.isLink_planeLink ho hg
  rw [hgC] at hL
  have : IsEmpty {D // IsCircleOf (f ⁻¹' {0}) D} := ⟨fun D => h0 D D.2⟩
  have hCc : IsCircleOf (f ⁻¹' {0} ∪ C) C := ⟨hC, subset_union_right, by
    rw [union_sdiff_right, ((hCf.mono_left (subset_cell C)).symm.sdiff_eq_left)]
    exact isClosed_singleton.preimage hf.contDiff.continuous⟩
  obtain ⟨k, hk⟩ := hp.exists_apply_mem hb.choose_spec.choose_spec.2.2
  obtain ⟨l, hl⟩ := hp.exists_apply_mem hd.choose_spec.choose_spec.2.2
  set L := planeLink κ K (f ⁻¹' {0} ∪ C)
  have hdeg {x : X} (hxV : (f ⁻¹' {0} ∪ C) ∩ V x = S x) :
      (∀ i, ∀ v ∈ part L i, 𝒯.tube x L v ∈ part L (i + 2)) ∨ ∃ n : ℤ, ∀ v, 𝒯.tube x L v = n • v :=
    (𝒯.isTubeAction x).apply_mem_or.imp
      (fun h => h L hL fun _ => 𝒯.mem_planeLink_iff_of_mem_place hxV)
      fun ⟨n, h⟩ => ⟨n, h L hL fun _ => 𝒯.mem_planeLink_iff_of_mem_place hxV⟩
  exact eq_zero_and_eq_zero (c₁ := fun _ => true) (c₂ := fun _ => false)
    (e.trans (.funUnique _ ℤ)) (fun h => Bool.noConfusion (congrFun h ⟨C, hCc⟩)) e' hp.disjoint
    (hp.iSup_eq_top _) hp.disjoint hk hl (hdeg hxV) (hdeg hyV)
    (ht hx hxV) (ht hy hyV) a

end FurtherProofs.SingularCube
