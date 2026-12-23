/-
The boundary extension of an equivariant homeomorphism of the half-plane onto a component.
-/
import Canon.Lemmas.Kleinian.Jordan.FloydMap
import Canon.Lemmas.Kleinian.JordanExtension
import Canon.Lemmas.Kleinian.Uniformisation.Dynamics

/-!
# Components with a Floyd map are Jordan discs

A group acts on the upper half of the sphere by matrices `A g` and on a set `U` by matrices
`B g`, and `φ` is an equivariant map of the half onto `U`.  The half is covered by the translates
of a compact set and of finitely many cusp regions `D j`, each closing up at one point `p j`, along
which `φ` tends to a point.  If the orbit of `φ o` follows that of `o` into a continuous injective
map `f` of the completed line, then `φ` extends by `f` to the completed closed half-plane, so `U`
is a Jordan disc.

## Main results

* `Kleinian.Uniformisation.CollapsesTo.tendsto_inv_apply`: the inverses tend to the repelling
  point.
* `Kleinian.Jordan.HasCuspData.tendsto_floyd`: `φ` tends to `f` at the line.
* `Kleinian.Jordan.HasCuspData.isJordanDisc`, `isJordanDisc_of_limitMap`: the Jordan disc.
-/

open Filter Topology Set Hyperbolic
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Uniformisation

/-- A subsequence of a collapsing sequence collapses in the same way. -/
theorem CollapsesTo.comp {g : ℕ → SL(2, ℂ)} {a b : OnePoint ℂ} (h : CollapsesTo g a b)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) : CollapsesTo (fun i => g (m i)) a b := fun z hz => by
  have key : ∀ (F : ℕ → OnePoint ℂ → OnePoint ℂ) (l l' : Filter (OnePoint ℂ)),
      Tendsto (fun q : ℕ × OnePoint ℂ => F q.1 q.2) (atTop ×ˢ l) l' →
        Tendsto (fun q : ℕ × OnePoint ℂ => F (m q.1) q.2) (atTop ×ˢ l) l' :=
    fun _ _ _ h' => h'.comp (hm.prodMap tendsto_id)
  exact key (fun i => moebiusAtInfinity (g i)) _ _ (h z hz)

/-- Points that stay away from the attracting point are carried by the inverses of a collapsing
sequence to the repelling point. -/
theorem CollapsesTo.tendsto_inv_apply {g : ℕ → SL(2, ℂ)} {a b : OnePoint ℂ}
    (h : CollapsesTo g a b) {x : OnePoint ℂ} (hx : x ≠ a) :
    Tendsto (fun n => moebiusAtInfinity (g n)⁻¹ x) atTop (𝓝 b) := by
  refine tendsto_def.2 fun V hV => ?_
  obtain ⟨V', hV'V, hV'o, hbV'⟩ := mem_nhds_iff.1 hV
  filter_upwards [h.eventually_forall_mem hV'o.isClosed_compl.isCompact (fun hb => hb hbV')
    (isOpen_compl_singleton.mem_nhds hx.symm)] with n hn
  by_contra hnot
  exact hn _ (fun h' => hnot (hV'V h')) (moebiusHomeomorph (g n) |>.apply_symm_apply x)

end Kleinian.Uniformisation

namespace Kleinian.Jordan

open Uniformisation

variable {G : Type*} [Group G] {κ : Type*}

/-- An equivariant map `φ` of the upper half of the sphere onto a part of the sphere, a compact
set `K` and cusp regions `D j` closing up at the points `p j` whose translates cover the half,
each translate normalised by a set `C j` away from the cusp, and the limits `P j` of `φ`. -/
structure HasCuspData (A B : G → SL(2, ℂ)) (φ : OnePoint ℂ → OnePoint ℂ) (o : OnePoint ℂ)
    (K : Set (OnePoint ℂ)) (D C : κ → Set (OnePoint ℂ)) (p P : κ → OnePoint ℂ) : Prop where
  /-- The matrices of the half leave every compact set. -/
  tendsto_left : Tendsto A cofinite (cocompact SL(2, ℂ))
  /-- The matrices of the image leave every compact set. -/
  tendsto_right : Tendsto B cofinite (cocompact SL(2, ℂ))
  /-- The group acts on the sphere through `A`. -/
  mul_left : ∀ g h x,
    moebiusAtInfinity (A (g * h)) x = moebiusAtInfinity (A g) (moebiusAtInfinity (A h) x)
  /-- The group acts on the sphere through `B`. -/
  mul_right : ∀ g h x,
    moebiusAtInfinity (B (g * h)) x = moebiusAtInfinity (B g) (moebiusAtInfinity (B h) x)
  /-- The half is invariant. -/
  mapsTo : ∀ g, MapsTo (moebiusAtInfinity (A g)) upperSphere upperSphere
  /-- The map is equivariant. -/
  equivariant : ∀ g, ∀ x ∈ upperSphere,
    φ (moebiusAtInfinity (A g) x) = moebiusAtInfinity (B g) (φ x)
  /-- The base point is in the half. -/
  mem : o ∈ upperSphere
  /-- The map is continuous on the half. -/
  continuousOn : ContinuousOn φ upperSphere
  /-- The image is open. -/
  isOpen : IsOpen (φ '' upperSphere)
  /-- The image misses two points. -/
  nontrivial : (φ '' upperSphere)ᶜ.Nontrivial
  /-- The compact part. -/
  isCompact : IsCompact K
  /-- The compact part lies in the half. -/
  subset : K ⊆ upperSphere
  /-- The cusp regions lie in the half. -/
  cusp_subset : ∀ j, D j ⊆ upperSphere
  /-- A cusp region reaches the line only at its cusp. -/
  closure_cusp : ∀ j, closure (D j) ⊆ insert (p j) upperSphere
  /-- The cusps are on the line. -/
  cusp_mem : ∀ j, p j ∈ realCircle
  /-- The normalising sets. -/
  isClosed_norm : ∀ j, IsClosed (C j)
  /-- The normalising sets avoid the cusps. -/
  cusp_notMem : ∀ j, p j ∉ C j
  /-- Along a cusp region the map tends to the limit of the cusp. -/
  tendsto_cusp : ∀ j, Tendsto φ (𝓝[D j] p j) (𝓝 (P j))
  /-- The cover. -/
  cover : ∀ x ∈ upperSphere, ∃ g, (∃ k ∈ K, moebiusAtInfinity (A g) k = x) ∨
    ∃ j, ∃ u ∈ D j, moebiusAtInfinity (A g) u = x ∧ moebiusAtInfinity (A g⁻¹) o ∈ C j
  /-- A sequence of the group carries the base point into the cusp. -/
  exists_seq : ∀ j, ∃ t : ℕ → G,
    Tendsto (fun m => moebiusAtInfinity (A (t m)) o) atTop (𝓝 (p j)) ∧
      Tendsto (fun m => moebiusAtInfinity (B (t m)) (φ o)) atTop (𝓝 (P j))

variable {A B : G → SL(2, ℂ)} {φ : OnePoint ℂ → OnePoint ℂ} {o : OnePoint ℂ}
  {K : Set (OnePoint ℂ)} {D C : κ → Set (OnePoint ℂ)} {p P : κ → OnePoint ℂ}
  {f : OnePoint ℂ → OnePoint ℂ}

/-- In an action by matrices the unit acts trivially. -/
theorem one_apply {T : G → SL(2, ℂ)} (h : ∀ g g' x,
    moebiusAtInfinity (T (g * g')) x = moebiusAtInfinity (T g) (moebiusAtInfinity (T g') x))
    (x : OnePoint ℂ) : moebiusAtInfinity (T 1) x = x := by
  have := h 1 1 x
  rw [mul_one] at this
  exact ((moebiusHomeomorph (T 1)).injective this).symm

/-- In an action by matrices the inverse acts as the inverse matrix. -/
theorem inv_apply {T : G → SL(2, ℂ)} (h : ∀ g g' x,
    moebiusAtInfinity (T (g * g')) x = moebiusAtInfinity (T g) (moebiusAtInfinity (T g') x))
    (g : G) (x : OnePoint ℂ) : moebiusAtInfinity (T g⁻¹) x = moebiusAtInfinity (T g)⁻¹ x := by
  have := h g g⁻¹ x
  rw [mul_inv_cancel, one_apply h] at this
  conv_rhs => rw [this, moebiusAtInfinity_inv_apply]

/-- The images of a sequence with finitely many values contain a constant subsequence; the
others leave every finite set. -/
theorem exists_const_or_tendsto_cofinite {α : Type*} (g : ℕ → α) :
    (∃ a, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, g (φ n) = a) ∨ Tendsto g atTop cofinite := by
  by_cases h : Tendsto g atTop cofinite
  · exact Or.inr h
  · rw [Tendsto, le_cofinite_iff_eventually_ne] at h
    push Not at h
    obtain ⟨a, ha⟩ := h
    obtain ⟨φ, hφ, hφa⟩ := extraction_of_frequently_atTop (frequently_map.1 ha)
    exact Or.inl ⟨a, φ, hφ, hφa⟩

/-- A point of the completed line is not in the half. -/
theorem notMem_upperSphere_of_mem_realCircle {x : OnePoint ℂ} (hx : x ∈ realCircle) :
    x ∉ upperSphere := by
  rintro ⟨z, hz, rfl⟩
  exact ne_of_gt hz (coe_mem_realCircle.1 hx)

/-- A point of the closed half-plane outside the open one is on the line. -/
theorem mem_realCircle_of_closedUpper {x : OnePoint ℂ} (hx : x ∈ closedUpper)
    (hx' : x ∉ upperSphere) : x ∈ realCircle :=
  ((Kleinian.Gluing.closedUpper_eq_union ▸ hx : x ∈ upperSphere ∪ realCircle)).resolve_left hx'

/-- The closure of the image of a cusp region has no point outside the image but the limit of the
cusp. -/
theorem HasCuspData.notMem_closure_image (hd : HasCuspData A B φ o K D C p P) {j : κ}
    {b : OnePoint ℂ} (hPb : P j ≠ b) (hbu : b ∉ φ '' upperSphere) : b ∉ closure (φ '' D j) :=
  fun h => by
  have : (comap φ (𝓝 b) ⊓ 𝓟 (D j)).NeBot := inf_principal_neBot_iff.2 fun s hs => by
    obtain ⟨t, ht, hts⟩ := mem_comap.1 hs
    obtain ⟨_, hyt, x, hx, rfl⟩ := mem_closure_iff_nhds.1 h t ht
    exact ⟨x, hts hyt, hx⟩
  set V := Ultrafilter.of (comap φ (𝓝 b) ⊓ 𝓟 (D j))
  have hV := Ultrafilter.of_le (comap φ (𝓝 b) ⊓ 𝓟 (D j))
  have hVD : D j ∈ V := hV (mem_inf_of_right (mem_principal_self _))
  have hVb : Tendsto φ V (𝓝 b) := tendsto_comap.mono_left (hV.trans inf_le_left)
  obtain ⟨v, hv, hVv⟩ := isClosed_closure.isCompact.ultrafilter_le_nhds V
    (le_principal_iff.2 (Filter.mem_of_superset hVD subset_closure))
  rcases hd.closure_cusp j hv with rfl | hv'
  · exact hPb (tendsto_nhds_unique
      ((hd.tendsto_cusp j).mono_left (le_inf hVv (le_principal_iff.2 hVD))) hVb)
  · have hcv := (hd.continuousOn.continuousAt (isOpen_upperSphere.mem_nhds hv')).tendsto
    exact hbu (tendsto_nhds_unique (hcv.mono_left hVv) hVb ▸ mem_image_of_mem φ hv')

/-- Inverses keep the half. -/
theorem HasCuspData.mem_upperSphere_iff (hd : HasCuspData A B φ o K D C p P) (g : G)
    (z : OnePoint ℂ) : moebiusAtInfinity (A g) z ∈ upperSphere ↔ z ∈ upperSphere := by
  refine ⟨fun h => ?_, fun h => hd.mapsTo _ h⟩
  have := hd.mapsTo g⁻¹ h
  rwa [inv_apply hd.mul_left, moebiusAtInfinity_inv_apply] at this

/-- The image is invariant. -/
theorem HasCuspData.mem_image_iff (hd : HasCuspData A B φ o K D C p P) (g : G) (z : OnePoint ℂ) :
    moebiusAtInfinity (B g) z ∈ φ '' upperSphere ↔ z ∈ φ '' upperSphere := by
  constructor
  · rintro ⟨v, hv, he⟩
    refine ⟨_, hd.mapsTo g⁻¹ hv, ?_⟩
    rw [hd.equivariant _ v hv, he, inv_apply hd.mul_right, moebiusAtInfinity_inv_apply]
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, hd.mapsTo _ hv, hd.equivariant _ v hv⟩

/-- Points of the half tending to the line are, along a subsequence, either the translates by one
element of points tending to a cusp, or translates by a sequence collapsing to their limit. -/
theorem HasCuspData.exists_pieces [Finite κ] (hd : HasCuspData A B φ o K D C p P)
    {y : ℕ → OnePoint ℂ} {ξ : OnePoint ℂ} (hy : ∀ n, y n ∈ upperSphere)
    (hξ : ξ ∈ realCircle) (hyξ : Tendsto y atTop (𝓝 ξ)) :
    ∃ m : ℕ → ℕ,
      (∃ j g₀ u, (∀ i, u i ∈ D j ∧ moebiusAtInfinity (A g₀) (u i) = y (m i)) ∧
        Tendsto u atTop (𝓝[D j] p j) ∧ moebiusAtInfinity (A g₀) (p j) = ξ) ∨
      ∃ g : ℕ → G, Tendsto g atTop cofinite ∧ ∃ b', b' ∉ upperSphere ∧
        CollapsesTo (fun i => A (g i)) ξ b' ∧
        ((∀ i, ∃ k ∈ K, moebiusAtInfinity (A (g i)) k = y (m i)) ∨
          ∃ j, b' ∈ C j ∧ ∀ i, ∃ u ∈ D j, moebiusAtInfinity (A (g i)) u = y (m i)) := by
  have hξu := notMem_upperSphere_of_mem_realCircle hξ
  choose g hg using fun n => hd.cover (y n) (hy n)
  obtain ⟨c, m₁, hm₁, hc⟩ : ∃ c : Option κ, ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ n,
      c.elim (∃ k ∈ K, moebiusAtInfinity (A (g (m n))) k = y (m n)) fun j =>
        ∃ u ∈ D j, moebiusAtInfinity (A (g (m n))) u = y (m n) ∧
          moebiusAtInfinity (A (g (m n))⁻¹) o ∈ C j := by
    choose c hc using fun n => (show ∃ c : Option κ,
        c.elim (∃ k ∈ K, moebiusAtInfinity (A (g n)) k = y n) fun j =>
          ∃ u ∈ D j, moebiusAtInfinity (A (g n)) u = y n ∧
            moebiusAtInfinity (A (g n)⁻¹) o ∈ C j from
      (hg n).elim (fun h => ⟨none, h⟩) fun ⟨j, h⟩ => ⟨some j, h⟩)
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, ∃ᶠ n in atTop, c n = c₀ := by
      by_contra! h
      exact ((eventually_all (ι := Option κ)).2 h).exists.elim fun n hn => hn (c n) rfl
    obtain ⟨m, hm, hmc⟩ := extraction_of_frequently_atTop hc₀
    exact ⟨c₀, m, hm, fun n => hmc n ▸ hc (m n)⟩
  have hyξ₁ : Tendsto (fun n => y (m₁ n)) atTop (𝓝 ξ) := hyξ.comp hm₁.tendsto_atTop
  rcases exists_const_or_tendsto_cofinite (fun n => g (m₁ n)) with ⟨g₀, m₂, hm₂, hg₀⟩ | hcof
  · refine ⟨fun i => m₁ (m₂ i), Or.inl ?_⟩
    set e := moebiusHomeomorph (A g₀)
    have hpre : Tendsto (fun i => e.symm (y (m₁ (m₂ i)))) atTop (𝓝 (e.symm ξ)) :=
      (e.symm.continuous.tendsto ξ).comp (hyξ₁.comp hm₂.tendsto_atTop)
    have hξ' : e.symm ξ ∉ upperSphere := fun h => hξu (e.apply_symm_apply ξ ▸ hd.mapsTo g₀ h)
    rcases c with _ | j
    · refine absurd (hd.subset (hd.isCompact.isClosed.mem_of_tendsto hpre
        (Eventually.of_forall fun i => ?_))) hξ'
      obtain ⟨k, hk, he⟩ := hc (m₂ i)
      rw [hg₀ i] at he
      rw [← he]
      exact (e.symm_apply_apply k).symm ▸ hk
    · have hu : ∀ i, e.symm (y (m₁ (m₂ i))) ∈ D j := fun i => by
        obtain ⟨u, hu, he, -⟩ := hc (m₂ i)
        rw [hg₀ i] at he
        rw [← he]
        exact (e.symm_apply_apply u).symm ▸ hu
      have hep : e.symm ξ = p j := (hd.closure_cusp j
        (mem_closure_of_tendsto hpre (Eventually.of_forall hu))).resolve_right hξ'
      exact ⟨j, g₀, _, fun i => ⟨hu i, e.apply_symm_apply _⟩,
        tendsto_nhdsWithin_iff.2 ⟨hep ▸ hpre, Eventually.of_forall hu⟩,
        hep ▸ e.apply_symm_apply ξ⟩
  · obtain ⟨m₂, hm₂, a', b', hA, -⟩ :=
      exists_collapsesTo (g := fun i => A (g (m₁ i))) (hd.tendsto_left.comp hcof)
    replace hA : CollapsesTo (fun i => A (g (m₁ (m₂ i)))) a' b' := hA
    have hout : upperSphereᶜ.Nontrivial := Set.nontrivial_of_mem_mem_ne
      infty_notMem_upperSphere (show ((0 : ℂ) : OnePoint ℂ) ∈ upperSphereᶜ by simp)
      (OnePoint.infty_ne_coe 0)
    have hb'u := hA.repelling_notMem isOpen_upperSphere hout fun i => hd.mem_upperSphere_iff _
    have ha'u := hA.attracting_notMem isOpen_upperSphere hout fun i => hd.mem_upperSphere_iff _
    have hlim := hyξ₁.comp hm₂.tendsto_atTop
    refine ⟨fun i => m₁ (m₂ i), Or.inr ⟨fun i => g (m₁ (m₂ i)), hcof.comp hm₂.tendsto_atTop,
      b', hb'u, ?_⟩⟩
    rcases c with _ | j
    · choose k hk he using fun i => hc (m₂ i)
      rw [tendsto_nhds_unique hlim ((hA.tendsto hd.isCompact (fun h => hb'u (hd.subset h))
        (Eventually.of_forall hk)).congr he)]
      exact ⟨hA, Or.inl fun i => ⟨k i, hk i, he i⟩⟩
    · choose u hu he huC using fun i => hc (m₂ i)
      have hbC : b' ∈ C j := (hd.isClosed_norm j).mem_of_tendsto
        ((hA.tendsto_inv_apply fun h => ha'u (h ▸ hd.mem)).congr fun i =>
          (inv_apply hd.mul_left _ _).symm) (Eventually.of_forall huC)
      have hb'D : b' ∉ closure (D j) := fun h =>
        (hd.closure_cusp j h).elim (fun h' => hd.cusp_notMem j (h' ▸ hbC)) hb'u
      rw [tendsto_nhds_unique hlim ((hA.tendsto isClosed_closure.isCompact hb'D
        (Eventually.of_forall fun i => subset_closure (hu i))).congr he)]
      exact ⟨hA, Or.inr ⟨j, hbC, fun i => ⟨u i, hu i, he i⟩⟩⟩

/-- A sequence carrying the base point to the line leaves every finite set. -/
theorem HasCuspData.tendsto_cofinite (hd : HasCuspData A B φ o K D C p P) {a : ℕ → G}
    {ξ : OnePoint ℂ} (hξ : ξ ∈ realCircle)
    (h : Tendsto (fun n => moebiusAtInfinity (A (a n)) o) atTop (𝓝 ξ)) :
    Tendsto a atTop cofinite := by
  refine le_cofinite_iff_eventually_ne.2 fun c => eventually_map.2 ?_
  filter_upwards [h.eventually_mem (isOpen_compl_singleton.mem_nhds
    (show ξ ∈ ({moebiusAtInfinity (A c) o} : Set (OnePoint ℂ))ᶜ from fun e =>
      notMem_upperSphere_of_mem_realCircle hξ
        (mem_singleton_iff.1 e ▸ hd.mapsTo c hd.mem)))] with n hn e
  exact hn (e ▸ rfl)

/-- Every point of the completed line is a limit point of the orbit of the base point. -/
theorem HasCuspData.realCircle_subset_limitPoints [Finite κ]
    (hd : HasCuspData A B φ o K D C p P) :
    realCircle ⊆ limitPoints fun g => moebiusAtInfinity (A g) o := by
  intro ξ hξ
  have hcl : ξ ∈ closure upperSphere := closure_coe_upper.symm ▸
    Kleinian.Gluing.closedUpper_eq_union ▸ Or.inr hξ
  have := OnePoint.isCountablyGenerated_nhds ξ
  have := mem_closure_iff_nhdsWithin_neBot.1 hcl
  obtain ⟨y₀, hy₀⟩ := exists_seq_tendsto (𝓝[upperSphere] ξ)
  obtain ⟨hy₀ξ, hy₀u⟩ := tendsto_nhdsWithin_iff.1 hy₀
  obtain ⟨N, hN⟩ := eventually_atTop.1 hy₀u
  obtain ⟨m, h⟩ := hd.exists_pieces (y := fun n => y₀ (n + N))
    (fun n => hN _ (Nat.le_add_left _ _)) hξ (hy₀ξ.comp (tendsto_add_atTop_nat N))
  rcases h with ⟨j, g₀, -, -, -, hgp⟩ | ⟨g, hg, b', hb', hA, -⟩
  · obtain ⟨t, htA, -⟩ := hd.exists_seq j
    have hlim : Tendsto (fun i => moebiusAtInfinity (A (g₀ * t i)) o) atTop (𝓝 ξ) := by
      simp only [hd.mul_left, ← hgp]
      exact ((continuous_moebiusAtInfinity (A g₀)).tendsto _).comp htA
    exact ⟨fun i => g₀ * t i, hd.tendsto_cofinite hξ hlim, hlim⟩
  · exact ⟨g, hg, hA.tendsto_apply fun h => hb' (h ▸ hd.mem)⟩

/-- **The map follows the Floyd map**: at every point of the line `φ` tends to `f`. -/
theorem HasCuspData.tendsto_floyd [Finite κ] (hd : HasCuspData A B φ o K D C p P)
    (hfi : InjOn f realCircle)
    (hlim : ∀ (g : ℕ → G) (ξ : OnePoint ℂ), ξ ∈ realCircle →
      Tendsto (fun n => moebiusAtInfinity (A (g n)) o) atTop (𝓝 ξ) →
      Tendsto (fun n => moebiusAtInfinity (B (g n)) (φ o)) atTop (𝓝 (f ξ)))
    {ξ : OnePoint ℂ} (hξ : ξ ∈ realCircle) : Tendsto φ (𝓝[upperSphere] ξ) (𝓝 (f ξ)) := by
  have := OnePoint.isCountablyGenerated_nhds ξ
  refine tendsto_of_seq_tendsto fun x hx => tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨hxξ, hxu⟩ := tendsto_nhdsWithin_iff.1 (hx.comp hns)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hxu
  set y : ℕ → OnePoint ℂ := fun n => x (ns (n + N))
  have hy : ∀ n, y n ∈ upperSphere := fun n => hN _ (Nat.le_add_left _ _)
  suffices h : ∃ m : ℕ → ℕ, Tendsto (fun i => φ (y (m i))) atTop (𝓝 (f ξ)) by
    obtain ⟨m, hm⟩ := h
    exact ⟨fun i => m i + N, hm⟩
  obtain ⟨m, ⟨j, g₀, u, hu, hup, hgp⟩ | ⟨g, hg, b', hb', hA, hpiece⟩⟩ :=
    hd.exists_pieces hy hξ (hxξ.comp (tendsto_add_atTop_nat N))
  · obtain ⟨t, htA, htB⟩ := hd.exists_seq j
    have hfξ : f ξ = moebiusAtInfinity (B g₀) (P j) := by
      refine tendsto_nhds_unique (hlim (fun i => g₀ * t i) ξ hξ ?_) ?_
      · simp only [hd.mul_left, ← hgp]
        exact ((continuous_moebiusAtInfinity (A g₀)).tendsto _).comp htA
      · simp only [hd.mul_right]
        exact ((continuous_moebiusAtInfinity (B g₀)).tendsto _).comp htB
    rw [hfξ]
    refine ⟨m, (((continuous_moebiusAtInfinity (B g₀)).tendsto _).comp
      ((hd.tendsto_cusp j).comp hup)).congr fun i => ?_⟩
    simp only [Function.comp_apply, ← hd.equivariant g₀ _ (hd.cusp_subset j (hu i).1), (hu i).2]
  · obtain ⟨m', hm', a, b, hB, -⟩ :=
      exists_collapsesTo (g := fun i => B (g i)) (hd.tendsto_right.comp hg)
    replace hB : CollapsesTo (fun i => B (g (m' i))) a b := hB
    replace hA : CollapsesTo (fun i => A (g (m' i))) ξ b' := hA.comp hm'.tendsto_atTop
    refine ⟨fun i => m (m' i), ?_⟩
    have hinvB : ∀ i z,
        moebiusAtInfinity (B (g (m' i))) z ∈ φ '' upperSphere ↔ z ∈ φ '' upperSphere :=
      fun i => hd.mem_image_iff _
    have hau := hB.attracting_notMem hd.isOpen hd.nontrivial hinvB
    have hbu := hB.repelling_notMem hd.isOpen hd.nontrivial hinvB
    have ho : φ o ∈ φ '' upperSphere := mem_image_of_mem _ hd.mem
    have hfξ : f ξ = a := tendsto_nhds_unique
      (hlim (fun i => g (m' i)) ξ hξ (hA.tendsto_apply fun h => hb' (h ▸ hd.mem)))
      (hB.tendsto_apply fun h => hbu (h ▸ ho))
    rw [hfξ]
    rcases hpiece with hK | ⟨j, hbC, hD⟩
    · choose k hk he using fun i => hK (m' i)
      refine (hB.tendsto (hd.isCompact.image_of_continuousOn (hd.continuousOn.mono hd.subset))
        (fun h => hbu (image_mono hd.subset h))
        (Eventually.of_forall fun i => mem_image_of_mem φ (hk i))).congr fun i => ?_
      rw [← hd.equivariant _ _ (hd.subset (hk i)), he i]
    · choose u hu he using fun i => hD (m' i)
      have hinv : Tendsto (fun i => moebiusAtInfinity (A (g (m' i))⁻¹) o) atTop (𝓝 b') :=
        (hA.tendsto_inv_apply fun h => notMem_upperSphere_of_mem_realCircle hξ
          (h ▸ hd.mem)).congr fun i => (inv_apply hd.mul_left _ _).symm
      have hb'r : b' ∈ realCircle := mem_realCircle_of_closedUpper (closure_coe_upper ▸
        mem_closure_of_tendsto hinv (Eventually.of_forall fun i => hd.mapsTo _ hd.mem)) hb'
      have hfb : f b' = b := tendsto_nhds_unique (hlim (fun i => (g (m' i))⁻¹) b' hb'r hinv)
        ((hB.tendsto_inv_apply fun h => hau (h ▸ ho)).congr fun i =>
          (inv_apply hd.mul_right _ _).symm)
      have hPb : P j ≠ b := by
        obtain ⟨t, htA, htB⟩ := hd.exists_seq j
        intro hP
        refine hd.cusp_notMem j ?_
        rw [hfi (hd.cusp_mem j) hb'r ((tendsto_nhds_unique (hlim t _ (hd.cusp_mem j) htA)
          htB).trans (hP.trans hfb.symm))]
        exact hbC
      refine (hB.tendsto isClosed_closure.isCompact (hd.notMem_closure_image hPb hbu)
        (Eventually.of_forall fun i => subset_closure (mem_image_of_mem φ (hu i)))).congr
        fun i => ?_
      rw [← hd.equivariant _ _ (hd.cusp_subset j (hu i)), he i]

/-- **A component with a Floyd map is a Jordan disc.** -/
theorem HasCuspData.isJordanDisc [Finite κ] (hd : HasCuspData A B φ o K D C p P)
    (hφ : InjOn φ upperSphere) (hfc : ContinuousOn f realCircle) (hfi : InjOn f realCircle)
    (hf : ∀ x ∈ realCircle, f x ∉ φ '' upperSphere)
    (hlim : ∀ (g : ℕ → G) (ξ : OnePoint ℂ), ξ ∈ realCircle →
      Tendsto (fun n => moebiusAtInfinity (A (g n)) o) atTop (𝓝 ξ) →
      Tendsto (fun n => moebiusAtInfinity (B (g n)) (φ o)) atTop (𝓝 (f ξ))) :
    Gluing.IsJordanDisc (φ '' upperSphere) := by
  classical
  have he : upperSphere.piecewise φ f '' upperSphere = φ '' upperSphere :=
    image_congr fun x hx => piecewise_eq_of_mem _ _ _ hx
  rw [← he]
  refine Gluing.isJordanDisc_of_extension ?_ ?_ (he.symm ▸ hd.isOpen)
  · intro x hx
    rw [Gluing.closedUpper_eq_union] at hx ⊢
    rcases hx with hx | hx
    · refine ((hd.continuousOn.continuousAt (isOpen_upperSphere.mem_nhds hx)).congr
        ?_).continuousWithinAt
      filter_upwards [isOpen_upperSphere.mem_nhds hx] with y hy
      exact (piecewise_eq_of_mem _ _ _ hy).symm
    · have hxu := notMem_upperSphere_of_mem_realCircle hx
      refine ContinuousWithinAt.union ?_ ?_ <;>
        rw [ContinuousWithinAt, piecewise_eq_of_notMem _ _ _ hxu]
      · exact (hd.tendsto_floyd hfi hlim hx).congr' (eventually_nhdsWithin_of_forall fun y hy =>
          (piecewise_eq_of_mem _ _ _ hy).symm)
      · exact (hfc x hx).congr' (eventually_nhdsWithin_of_forall fun y hy =>
          (piecewise_eq_of_notMem _ _ _ (notMem_upperSphere_of_mem_realCircle hy)).symm)
  · rw [Gluing.closedUpper_eq_union]
    intro x hx y hy hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      simp only [piecewise_eq_of_mem, piecewise_eq_of_notMem, hx, hy, not_false_eq_true,
        notMem_upperSphere_of_mem_realCircle] at hxy
    · exact hφ hx hy hxy
    · exact absurd ⟨x, hx, hxy⟩ (hf y hy)
    · exact absurd ⟨y, hy, hxy.symm⟩ (hf x hx)
    · exact hfi hx hy hxy

/-- **Limit maps in both directions give the Jordan disc**: continuous maps in the two directions
between the limit points of the two orbits, each compatible with the limits of sequences. -/
theorem HasCuspData.isJordanDisc_of_limitMap [Finite κ] (hd : HasCuspData A B φ o K D C p P)
    (hφ : InjOn φ upperSphere) {f k : OnePoint ℂ → OnePoint ℂ}
    (hfc : ContinuousOn f (limitPoints fun g => moebiusAtInfinity (A g) o))
    (hf : ∀ (a : ℕ → G) x, Tendsto a atTop cofinite →
      Tendsto ((fun g => moebiusAtInfinity (A g) o) ∘ a) atTop (𝓝 x) →
      Tendsto ((fun g => moebiusAtInfinity (B g) (φ o)) ∘ a) atTop (𝓝 (f x)))
    (hk : ∀ (a : ℕ → G) x, Tendsto a atTop cofinite →
      Tendsto ((fun g => moebiusAtInfinity (B g) (φ o)) ∘ a) atTop (𝓝 x) →
      Tendsto ((fun g => moebiusAtInfinity (A g) o) ∘ a) atTop (𝓝 (k x))) :
    Gluing.IsJordanDisc (φ '' upperSphere) := by
  have hsub := hd.realCircle_subset_limitPoints
  refine hd.isJordanDisc hφ (hfc.mono hsub) (fun x hx y hy hxy => ?_) (fun x hx => ?_)
    fun a ξ hξ h => hf a ξ (hd.tendsto_cofinite hξ h) h
  · rw [← limitMap_apply_limitMap hf hk (hsub hx), hxy, limitMap_apply_limitMap hf hk (hsub hy)]
  · obtain ⟨a, ha, hax⟩ := hsub hx
    have hB := hf a x ha hax
    obtain ⟨m, hm, c, d, hcd, -⟩ :=
      exists_collapsesTo (g := fun i => B (a i)) (hd.tendsto_right.comp ha)
    replace hcd : CollapsesTo (fun i => B (a (m i))) c d := hcd
    have hinv : ∀ i z,
        moebiusAtInfinity (B (a (m i))) z ∈ φ '' upperSphere ↔ z ∈ φ '' upperSphere :=
      fun i => hd.mem_image_iff _
    rw [tendsto_nhds_unique (hB.comp hm.tendsto_atTop) (hcd.tendsto_apply fun h =>
      hcd.repelling_notMem hd.isOpen hd.nontrivial hinv (h ▸ mem_image_of_mem φ hd.mem))]
    exact hcd.attracting_notMem hd.isOpen hd.nontrivial hinv

end Kleinian.Jordan

end
