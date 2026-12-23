import Canon.Lemmas.Bordism.Higher.BoundaryFamilies
import Canon.Lemmas.HigherFusion.Ribbon.Bun.BundleCharts
import Canon.Lemmas.HigherFusion.Ribbon.Bun.ChartRestrictions

/-!
# Charts that are smooth on the faces of a simplex

A conically smooth family over a simplex may have, over each proper face, a structure that is smooth
across the walls, such that these structures agree over the common faces.  Then there are, near
every point of a wall with two sides, coordinates of the family that are smooth for all of them.
They are found one face after the other.  If `θ` are smooth coordinates over the new face and `r` is
a retraction of the simplex onto it which keeps the other faces, then the new coordinates of a point
over the parameters `p` are the values of `θ` at the point over `r p` with the same old coordinates.

## Main results

* `HigherFusion.SmoothSpace.IsChart.exists_along`: the step for one face.
* `HigherFusion.SmoothSpace.exists_isChart_of_faces`: the coordinates.
-/

open CategoryTheory Simplicial Set Filter Topology
open HigherBord
open scoped ContDiff

noncomputable section

namespace HigherFusion.SmoothSpace

open ParameterSpace (simplex IsSmooth)
open Region (simplexMap isSmooth_simplexMap)
open ConstructibleBundle (isSmooth_pullParam)

variable {P : ParameterSpace} {k l : ℕ}

/-- Whether a map is smooth depends only on its values on its domain. -/
theorem mem_smooth_iff_of_eqOn {n : ℕ} {j : Fin (n + 1)} (X : SmoothSpace P n) {c d : Plot P j k}
    (h : c.domain = d.domain) (hb : ∀ v ∈ d.domain, c.base v = d.base v)
    (hp : ∀ v ∈ d.domain, c.place v = d.place v) : c ∈ X.smooth j k ↔ d ∈ X.smooth j k := by
  obtain ⟨D, b, p, hc⟩ := c
  obtain rfl : D = d.domain := h
  exact ⟨fun H => X.mem_smooth j k _ fun v hv => ⟨_, H, eventually_mem_nhdsWithin.mono
      fun w hw => ⟨hw, hb w hw, hp w hw⟩⟩,
    fun H => X.mem_smooth j k _ fun v hv => ⟨_, H, eventually_mem_nhdsWithin.mono
      fun w hw => ⟨hw, (hb w hw).symm, (hp w hw).symm⟩⟩⟩

/-- The condition on the coordinates of a smooth map depends only on their values on its domain. -/
theorem sides_congr {e : Prop} {m : Set ℝ × Set ℝ} {D : Set (Fin k → ℝ)}
    {f f' : (Fin k → ℝ) → Fin 3 → ℝ} (hf : EqOn f f' D) :
    (ContDiffOn ℝ ∞ f D ∧ (e → m.2.Nonempty → ∀ v ∈ D, ∃ s : ℤˣ, ∀ᶠ w in 𝓝[D] v,
      0 ≤ (s : ℤ) * f w 2)) ↔ ContDiffOn ℝ ∞ f' D ∧ (e → m.2.Nonempty → ∀ v ∈ D, ∃ s : ℤˣ,
        ∀ᶠ w in 𝓝[D] v, 0 ≤ (s : ℤ) * f' w 2) :=
  and_congr (contDiffOn_congr hf) <| imp_congr_right fun _ => imp_congr_right fun _ =>
    forall₂_congr fun _ _ => exists_congr fun _ => eventually_congr <|
      eventually_mem_nhdsWithin.mono fun _ hw => by rw [hf hw]

section

variable {Y Z : SmoothSpace P 0} {O : Set (P.Places 0)} {t : P.Places 0 → Fin 3 → ℝ}
  {κ : (Fin 3 → ℝ) × P.Point → P.Places 0} {x : P.Places 0}

/-- The restriction of a chart to the points with coordinates in an open set. -/
theorem IsChart.restrict [FiniteDimensional ℝ P.Vec] {e : Prop} {m : Set ℝ × Set ℝ}
    (h : Y.IsChart e m O t κ) {N : Set ((Fin 3 → ℝ) × P.Point)} (hN : _root_.IsOpen N) :
    Y.IsChart e m (O ∩ {x | (t x, x.1.1) ∈ N}) t κ :=
  inter_eq_right.2 inter_subset_left ▸ h.inter (h.isOpen_inter_preimage hN)

/-- **One face.**  Let `Z` be a structure that is smooth across the walls on the restriction of the
family `Y` along `g`, and let `r` be a smooth map of the parameters to fixed points of `g`.  Then
there are coordinates `t'` of `Y` such that a map to `Y` has smooth coordinates `t'` if and only if
the map `d` over `r` with the same coordinates `t` is smooth for `Z`. -/
theorem IsChart.exists_along [FiniteDimensional ℝ P.Vec] (h : Y.IsChart True (univ, {0}) O t κ)
    (hx : x ∈ Y.wall) (hxO : x ∈ O) {g r : P.Point → P.Point} (hg : IsSmooth g) (hr : IsSmooth r)
    (hgr : ∀ p, g (r p) = r p) (hrx : r x.1.1 = x.1.1)
    (hZ : ∀ x ∈ Z.space, ∃ m ∈ wallModels, ∃ O t κ, x ∈ O ∧ Z.IsChart False m O t κ)
    (hZY : Z.bend = Y.pull g hg) :
    ∃ O' t' κ', (x ∈ O' ∧ O' ⊆ O) ∧ Y.IsChart True (univ, {0}) O' t' κ' ∧
      ∀ (k : ℕ) (c : Plot P (0 : Fin 1) k), (∀ v ∈ c.domain, c.point v ∈ O') →
        ∃ d : Plot P (0 : Fin 1) k, d.domain = c.domain ∧
          (∀ v, (d.base v).1.1 = r (c.base v).1.1) ∧
          (∀ v ∈ c.domain, d.point v ∈ O ∧ t (d.point v) = t (c.point v)) ∧
            (d ∈ Z.smooth 0 k ↔ ContDiffOn ℝ ∞ (fun v => t' (c.point v)) c.domain) := by
  have hgp {y : P.Places 0} (hy : g y.1.1 = y.1.1) : ((g y.1.1, y.1.2), y.2) = y :=
    Prod.ext (Prod.ext hy rfl) rfl
  have hgx : g x.1.1 = x.1.1 := by rw [← hrx, hgr]
  -- coordinates for `Z`
  have hxw : x ∈ (Y.pull g hg).wall := (congrArg (· ∈ Y.wall) (hgp hgx)).mpr hx
  obtain ⟨m, hm, U, θ, η, hxU, hθ⟩ := hZ x (hZY.symm ▸ (Y.pull g hg).wall_subset hxw :)
  have hθ' : (Y.pull g hg).IsChart True m U θ η := hZY ▸ hθ.bend hm
  have hp := h.pull hg
  have hxp := (congrArg (· ∈ O) (hgp hgx)).mpr hxO
  obtain rfl : m = (univ, {0}) := hθ'.eq_of_mem_wall hm hxU hxw hp hxp
  -- the point over the face with given coordinates
  have hr' : Continuous fun z : (Fin 3 → ℝ) × P.Point => (z.1, r z.2) :=
    continuous_fst.prodMk (hr.continuous.comp continuous_snd)
  let R (z : (Fin 3 → ℝ) × P.Point) : P.Places 0 := κ (z.1, r z.2)
  let N : Set ((Fin 3 → ℝ) × P.Point) :=
    interior {z | (R z ∈ O ∧ t (R z) = z.1 ∧ (R z).1.1 = r z.2) ∧ R z ∈ U}
  have hxN : (t x, x.1.1) ∈ N := by
    have e : (t ((g x.1.1, x.1.2), x.2), x.1.1) = (t x, r x.1.1) := by rw [hgp hgx, hrx]
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [(hr'.tendsto (t x, x.1.1)).eventually (hrx.symm ▸ h.right_inv x hxO),
      (hr'.tendsto (t x, x.1.1)).eventually (e ▸ hp.eventually_mem hxp hθ'.isOpen hxU)] with z h₁ h₂
    refine ⟨h₁ trivial, (congrArg (· ∈ U) ?_).mp (h₂ trivial)⟩
    rw [hgr]
    exact Prod.ext (Prod.ext (h₁ trivial).2.2.symm (Subsingleton.elim _ _)) rfl
  let O' : Set (P.Places 0) := O ∩ {z | (t z, z.1.1) ∈ N}
  have hO (z) (hz : z ∈ O') : (R (t z, z.1.1) ∈ O ∧ t (R (t z, z.1.1)) = t z ∧
      (R (t z, z.1.1)).1.1 = r z.1.1) ∧ R (t z, z.1.1) ∈ U := (interior_subset : N ⊆ _) hz.2
  have hN : Y.IsChart True (univ, {0}) O' t κ := h.restrict isOpen_interior
  have hd (k) (c : Plot P (0 : Fin 1) k) (hc : ∀ v ∈ c.domain, c.point v ∈ O') :
      ∃ d : Plot P (0 : Fin 1) k, d.domain = c.domain ∧ (∀ v, (d.base v).1.1 = r (c.base v).1.1) ∧
        ∀ v ∈ c.domain, d.point v = R (t (c.point v), (c.point v).1.1) :=
    ⟨{ c.along (isSmooth_pullParam hr 0) fun _ h => h with
      place := fun v => (R (t (c.point v), (c.point v).1.1)).2 }, rfl, fun _ => rfl, fun v hv =>
        Prod.ext (Prod.ext (hO _ (hc v hv)).1.2.2.symm (Subsingleton.elim _ _)) rfl⟩
  refine ⟨O', fun z => θ (R (t z, z.1.1)), fun z => κ (t (η (z.1, r z.2)), z.2),
    ⟨⟨hxO, hxN⟩, inter_subset_left⟩, ⟨hN.isOpen, hN.subset, fun z hz => ⟨trivial, ?_⟩,
      fun z hz => ?_, fun z hz => ?_, fun k c hc => ?_⟩, fun k c hc => ?_⟩
  · obtain ⟨⟨-, h₂, h₃⟩, h₄⟩ := hO z hz
    have e := (hθ.left_inv _ h₄).2
    rw [h₃] at e
    simp only [e, h₂, (hN.left_inv z hz).2, R]
  · obtain ⟨⟨h₁, h₂, h₃⟩, h₄⟩ := hO z hz
    have hrz := hr'.tendsto (θ (R (t z, z.1.1)), z.1.1)
    have hgR := hgp (y := R (t z, z.1.1)) (by rw [h₃, hgr])
    have hη (W : Set (Fin 3 → ℝ)) (hW : _root_.IsOpen W) (hzW : t z ∈ W) :
        ∀ᶠ w in 𝓝 (θ (R (t z, z.1.1)), z.1.1), (η (w.1, r w.2) ∈ O ∧ t (η (w.1, r w.2)) ∈ W) ∧
          θ (η (w.1, r w.2)) = w.1 ∧ (η (w.1, r w.2)).1.1 = r w.2 := by
      filter_upwards [hrz.eventually (h₃ ▸ hθ.right_inv _ h₄),
        hrz.eventually (h₃ ▸ hθ'.eventually_mem h₄ (hp.isOpen_inter_preimage
          (hW.preimage continuous_fst)) ⟨(congrArg (· ∈ O) hgR).mpr h₁,
            (congrArg (fun y => t y ∈ W) hgR).mpr (h₂.symm ▸ hzW)⟩)] with w hw hw'
      obtain ⟨-, h₅, h₆⟩ := hw trivial
      have hgw := hgp (y := η (w.1, r w.2)) (by rw [h₆, hgr])
      exact ⟨(congrArg (fun y => y ∈ O ∧ t y ∈ W) hgw).mp (hw' trivial), h₅, h₆⟩
    have ht : Tendsto (fun w : (Fin 3 → ℝ) × P.Point => (t (η (w.1, r w.2)), w.2))
        (𝓝 (θ (R (t z, z.1.1)), z.1.1)) (𝓝 (t z, z.1.1)) :=
      ((nhds_basis_opens _).tendsto_right_iff.2 fun W hW => (hη W hW.2 hW.1).mono
        fun w hw => hw.1.2).prodMk_nhds continuous_snd.continuousAt
    filter_upwards [hη univ isOpen_univ trivial, ht.eventually (hN.right_inv z hz)] with w h₅ h₆ _
    obtain ⟨h₇, h₈, h₉⟩ := h₆ trivial
    have e := (h.left_inv _ h₅.1.1).2
    rw [h₅.2.2] at e
    refine ⟨h₇, ?_, h₉⟩
    simp only [h₈, h₉, R, e, h₅.2.1]
  · obtain ⟨⟨h₁, h₂, h₃⟩, h₄⟩ := hO z hz
    have e := h.mem_wall _ h₁
    rw [h₂] at e
    rw [hN.mem_wall z hz, ← e, ← hθ'.mem_wall _ h₄]
    exact iff_of_eq (congrArg (· ∈ Y.wall) (hgp (by rw [h₃, hgr])).symm)
  · obtain ⟨⟨D, b, p, hD⟩, hdc, hb, hdR⟩ := hd k c hc
    obtain rfl : D = c.domain := hdc
    have hO' (v) (hv : v ∈ c.domain) := hO _ (hc v hv)
    rw [← sides_congr (f := fun v => θ _) fun v hv => congrArg θ (hdR v hv),
      ← hθ'.mem_smooth k ⟨c.domain, b, p, hD⟩ fun v hv => (hdR v hv).symm ▸ (hO' v hv).2,
      hN.mem_smooth k c hc, ← sides_congr (f := fun v => t _) fun v hv =>
        (congrArg t (hdR v hv)).trans (hO' v hv).1.2.1,
      ← h.mem_smooth k ⟨c.domain, b, p, hD⟩ fun v hv => (hdR v hv).symm ▸ (hO' v hv).1.1]
    exact Y.mem_smooth_iff_of_eqOn rfl (fun v _ => Subtype.ext (Prod.ext
      ((congrArg g (hb v)).trans ((hgr _).trans (hb v).symm)).symm rfl)) fun _ _ => rfl
  · obtain ⟨d, hdc, hb, hdR⟩ := hd k c hc
    refine ⟨d, hdc, hb, fun v hv => ?_, ?_⟩
    · rw [hdR v hv]
      exact ⟨(hO _ (hc v hv)).1.1, (hO _ (hc v hv)).1.2.1⟩
    · rw [hθ.mem_smooth k d fun v hv => (hdR v (hdc ▸ hv)).symm ▸ (hO _ (hc v (hdc ▸ hv))).2, hdc]
      simp only [false_imp_iff, and_true]
      exact contDiffOn_congr fun v hv => congrArg θ (hdR v hv)

end

/-- **Coordinates that are smooth on the faces.**  Let a conically smooth family over the simplex
have structures over the faces that are smooth across the walls and agree over the common faces.
Near every point of a wall with two sides there are coordinates that are smooth for all of them. -/
theorem exists_isChart_of_faces {Y : SmoothSpace (simplex l) 0}
    {X : FaceRetraction l → SmoothSpace (simplex l) 0} (hX : ∀ α, (X α).IsConstructibleBundle)
    (hXY : ∀ α, (X α).bend = Y.pull (simplexMap α.1.toOrderHom) (isSmooth_simplexMap _))
    (hXX : ∀ α γ : FaceRetraction l, γ.1 ≫ α.1 = γ.1 →
      (X α).pull (simplexMap γ.1.toOrderHom) (isSmooth_simplexMap _) = X γ)
    {x : (simplex l).Places 0} (hx : x ∈ Y.wall) {O : Set ((simplex l).Places 0)}
    {t : (simplex l).Places 0 → Fin 3 → ℝ} {κ : (Fin 3 → ℝ) × (simplex l).Point → _}
    (h : Y.IsChart True (univ, {0}) O t κ) (hxO : x ∈ O) :
    ∃ O' t' κ', x ∈ O' ∧ Y.IsChart True (univ, {0}) O' t' κ' ∧
      ∀ (α : FaceRetraction l) (k : ℕ), ∀ c ∈ (X α).smooth 0 k,
        (∀ v ∈ c.domain, simplexMap α.1.toOrderHom (c.base v).1.1 = (c.base v).1.1) →
          (∀ v ∈ c.domain, c.point v ∈ O') →
            ContDiffOn ℝ ∞ (fun v => t' (c.point v)) c.domain := by
  -- over a smaller face the structures agree
  have hA {α γ : FaceRetraction l} (hγ : ∀ i, α.1.toOrderHom (γ.1.toOrderHom i) = γ.1.toOrderHom i)
      {k : ℕ} {c : Plot (simplex l) (0 : Fin 1) k}
      (hc : ∀ v ∈ c.domain, simplexMap γ.1.toOrderHom (c.base v).1.1 = (c.base v).1.1) :
      c ∈ (X γ).smooth 0 k ↔ c ∈ (X α).smooth 0 k := by
    rw [← hXX α γ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hγ)))]
    exact (X α).mem_smooth_iff_of_eqOn rfl (fun v hv => Subtype.ext (Prod.ext (hc v hv) rfl))
      fun _ _ => rfl
  obtain ⟨i₀, hi₀⟩ : ∃ i, x.1.1.1 i ≠ 0 := by
    by_contra! h0
    exact zero_ne_one ((Finset.sum_eq_zero fun i _ => h0 i).symm.trans x.1.1.2)
  -- the faces that miss one of the vertices in `S`
  have H (S : Finset (Fin (l + 1))) : (∀ k ∈ S, x.1.1.1 k = 0) →
      ∃ O' t' κ', x ∈ O' ∧ Y.IsChart True (univ, {0}) O' t' κ' ∧ ∀ k ∈ S, ∀ α : FaceRetraction l,
        (∀ i, α.1.toOrderHom i ≠ k) → ∀ (q : ℕ) (c : Plot (simplex l) (0 : Fin 1) q),
          (∀ v ∈ c.domain, simplexMap α.1.toOrderHom (c.base v).1.1 = (c.base v).1.1) →
            (∀ v ∈ c.domain, c.point v ∈ O') → (c ∈ (X α).smooth 0 q ↔
              ContDiffOn ℝ ∞ (fun v => t' (c.point v)) c.domain) := by
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨O, t, κ, hxO, h, by simp⟩
    | insert k S hk ih =>
      intro hS
      obtain ⟨O, t, κ, hxO, h, ih⟩ := ih fun k' hk' => hS k' (Finset.mem_insert_of_mem hk')
      have hxk := hS k (Finset.mem_insert_self k S)
      have hik : i₀ ≠ k := fun e => hi₀ (e ▸ hxk)
      obtain ⟨β, hβ, hβ'⟩ := FaceRetraction.exists_of_ne_univ (T := {k}ᶜ) ⟨i₀, by simpa using hik⟩
        (by simp)
      -- the retraction that keeps the other faces
      let ρ : Fin (l + 1) → Fin (l + 1) := Function.update id k i₀
      have hρk : ρ k = i₀ := Function.update_self ..
      have hρi {i} (hi : i ≠ k) : ρ i = i := Function.update_of_ne hi _ _
      have hρ (i) : ρ i ≠ k := by
        by_cases hi : i = k
        · rwa [hi, hρk]
        · rwa [hρi hi]
      have hk' {i} : i ∉ ({k}ᶜ : Finset (Fin (l + 1))) ↔ i = k := by simp
      have hfix {p : ExtSimplex l} (hp : p.1 k = 0) : ExtSimplex.map ρ p = p :=
        ExtSimplex.map_retraction (A := {k}ᶜ) (fun i => by simpa using hρ i)
          (fun i hi => hρi (by simpa using hi)) fun i hi => hk'.1 hi ▸ hp
      obtain ⟨O', t', κ', ⟨hxO', hO'⟩, h', H⟩ := h.exists_along hx hxO
        (isSmooth_simplexMap β.1.toOrderHom) (r := ExtSimplex.map ρ)
          ((ExtSimplex.pushforward ρ).contDiff.comp (contDiff_retractToSimplex l))
            (fun p => ExtSimplex.map_retraction hβ hβ' fun i hi =>
              hk'.1 hi ▸ ExtSimplex.map_apply_eq_zero hρ p) (hfix hxk)
                (fun _ hx => (hX β).exists_isChart hx) (hXY β)
      refine ⟨O', t', κ', hxO', h', fun k' hk' α hα q c hc hcO => ?_⟩
      obtain ⟨d, hdc, hdb, hdt, hd⟩ := H q c hcO
      rw [← hd]
      obtain rfl | hk' := Finset.mem_insert.1 hk'
      · have hcd (v) (hv : v ∈ d.domain) : c.point v = d.point v := by
          rw [hdc] at hv
          have e : (d.point v).1.1 = (c.point v).1.1 := (hdb v).trans (hfix
            (hc v hv ▸ ExtSimplex.map_apply_eq_zero hα _))
          rw [← (h.left_inv _ (hdt v hv).1).2, (hdt v hv).2, e, (h.left_inv _ (hO' (hcO v hv))).2]
        rw [hA (fun i => hβ' _ (by simpa using hα i)) hc]
        exact (X β).mem_smooth_iff_of_eqOn hdc.symm (fun v hv => Subtype.ext (Prod.ext
          (congrArg (fun z => z.1.1) (hcd v hv)) (funext fun i => Fin.elim0 i)))
            fun v hv => congrArg Prod.snd (hcd v hv)
      · have hk₀ : i₀ ≠ k' := fun e => hi₀ (e ▸ hS k' (Finset.mem_insert_of_mem hk'))
        have hT {i} : i ∈ ({k, k'}ᶜ : Finset (Fin (l + 1))) ↔ i ≠ k ∧ i ≠ k' := by simp
        obtain ⟨γ, hγ, hγ'⟩ := FaceRetraction.exists_of_ne_univ (T := {k, k'}ᶜ)
          ⟨i₀, hT.2 ⟨hik, hk₀⟩⟩ fun e => (hT.1 (e ▸ Finset.mem_univ k)).1 rfl
        have hγd (v) (hv : v ∈ d.domain) :
            simplexMap γ.1.toOrderHom (d.base v).1.1 = (d.base v).1.1 := by
          refine ExtSimplex.map_retraction hγ hγ' fun i hi => ?_
          rw [hdb, ← hc v (hdc ▸ hv)]
          refine (congrArg (fun p : ExtSimplex l => p.1 i) (ExtSimplex.map_comp _ ρ _)).symm.trans
            (ExtSimplex.map_apply_eq_zero
              (fun j e => hi (hT.2 ⟨fun h => hρ _ (e.trans h), fun hi => ?_⟩)) _)
          by_cases hj : α.1.toOrderHom j = k
          · exact hk₀ (hρk.symm.trans ((congrArg ρ hj.symm).trans (e.trans hi)))
          · exact hα j ((hρi hj).symm.trans (e.trans hi))
        rw [ih k' hk' α hα q c hc fun v hv => hO' (hcO v hv),
          ← hA (fun i => hβ' _ (by simpa using (hT.1 (hγ i)).1)) hγd,
          ih k' hk' γ (fun i => (hT.1 (hγ i)).2) q d hγd fun v hv => (hdt v (hdc ▸ hv)).1, hdc]
        exact contDiffOn_congr fun v hv => (hdt v hv).2.symm
  obtain ⟨O', t', κ', hxO', h', H⟩ := H {k | x.1.1.1 k = 0} (by simp)
  -- a part that meets no other face
  let N : Set ((Fin 3 → ℝ) × (simplex l).Point) := {w | ∀ i, x.1.1.1 i ≠ 0 → w.2.1 i ≠ 0}
  have hN : _root_.IsOpen N := by
    simp only [N, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => isOpen_ne_fun
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)) continuous_const
  refine ⟨O' ∩ {z | (t' z, z.1.1) ∈ N}, t', κ', ⟨hxO', fun _ hi => hi⟩, h'.restrict hN,
    fun α k c hc hcb hcO v hv => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, ∀ j, α.1.toOrderHom j ≠ i := by
    simpa [Function.Surjective] using α.2.2
  have hxi : x.1.1.1 i = 0 := by
    by_contra h0
    exact (hcO v hv).2 i h0 (hcb v hv ▸ ExtSimplex.map_apply_eq_zero hi _)
  exact (H i (by simpa using hxi) α hi k c hcb fun v hv => (hcO v hv).1).1 hc v hv

end HigherFusion.SmoothSpace

end
