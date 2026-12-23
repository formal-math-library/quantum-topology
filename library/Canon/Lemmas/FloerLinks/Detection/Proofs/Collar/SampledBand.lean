/-
Lemmas only: a fine sampling of a sheet with an opposite rim keeps the bands and the crossings.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.BandColumns
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.SampledClimb

/-!
# The bands of a collar sampling

In fine samplings of a placed sheet with its rim opposite to a sign the rank of the old squares
keeps to bands along their sides, for any width between three thirty-seconds and an eighth of the
mesh: along every column at a straight index it does not grow inwards.  Where tongues pass between
two old squares the subsquare they leave from has rank `0` at a straight index of the common
side: a face of the other sign at that edge would be a third square with the value of the first.

## Main results

* `FloerLinks.Lattice.HasOppositeRim.sampledBand`
-/

noncomputable section

open Set Grid.Cubical
open FloerLinks.Detection (refinedCurve refinedNext exists_axis_of_adjacent
  adjacent_of_boundary_ne_zero boundary_swap edgeSign_eq_one_or)
open scoped ContDiff Manifold

namespace FloerLinks.Lattice

variable {N M : ℕ} {κ a δ₁ : ℝ} {L : Layout} {c₀ c₁ : Vertex} {slab : Finset Vertex}
  {above : Vertex → Bool} {P : Canon.Sutured.Piece Canon.SphereThree}
  {φ : Canon.SphereThree → ℂ} {e : Canon.SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ Canon.SphereThree}
  {g : Space → ℂ}

open Classical in
/-- The rank of a subsquare by the sides of its square in the region. -/
theorem Layout.splitRank_subsquare (hM : 0 < M) (hc : SameRegion L.sheets c₀ (coarseCube M c₁))
    {s f : Square} (hs : s ∈ L.sheets) (hf : IsSubsquare M s f) :
    (L.refined M).splitRank slab above c₁ f =
      if L.IsFaceOf c₀ s true then colourRank slab above (L.neg s == true) (f.cubeOn true)
      else if L.IsFaceOf c₀ s false then colourRank slab above (L.neg s == false) (f.cubeOn false)
      else 0 := by
  have hiff : ∀ up, SameRegion (L.refined M).sheets c₁ (f.cubeOn up) ↔ L.IsFaceOf c₀ s up :=
    fun up => by
      rw [sameRegion_refined_iff hM, hf.coarseCube_cubeOn hM]
      exact ⟨fun h => ⟨hs, hc.trans h⟩, fun h => hc.symm.trans h.2⟩
  simp only [splitRank, hiff, (refined_keep hM hf).1]

/-- Two squares with boundary at one edge share a point inside it. -/
theorem exists_common_point {f g : Square} {u v : Vertex} (hf : f.boundary u v ≠ 0)
    (hg : g.boundary u v ≠ 0) : ∃ (P : Plane) (b : Vertex),
      ofCoord (fun q => (normalCoord q b : ℝ) + if q = P then 1 / 2 else 0) ∈
        f.carrier ∩ g.carrier := by
  obtain ⟨P, rfl | rfl⟩ := exists_axis_of_adjacent (adjacent_of_boundary_ne_zero hf)
  · exact ⟨P, u, midpoint_mem_carrier hf, midpoint_mem_carrier hg⟩
  · rw [boundary_swap, neg_ne_zero] at hf hg
    exact ⟨P, v, midpoint_mem_carrier hf, midpoint_mem_carrier hg⟩

/-- The coordinates of the ends of an edge. -/
theorem normalCoord_add_of_edge {r : Plane} {a u v : Vertex}
    (h : (u = a ∧ v = r.normal.translate a) ∨ (v = a ∧ u = r.normal.translate a)) (x : Plane) :
    normalCoord x u + normalCoord x v = 2 * normalCoord x a + if x = r then 1 else 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals cases r <;> cases x <;> simp [normalCoord, Plane.normal, Vertex.translate] <;> ring

/-- Two subsquares at one edge, the first inside a side of its square, share a point inside it. -/
theorem exists_inner_point (hM : 0 < M) {s t f g : Square} (hf : IsSubsquare M s f)
    (hg : IsSubsquare M t g) {u v : Vertex} (hfv : f.boundary u v ≠ 0) (hgv : g.boundary u v ≠ 0)
    {r : Plane} (hr : r ≠ s.plane) {k : ℕ} (hk : 0 < k) (hk' : k + 1 < M)
    (hfr : normalCoord r f.base = M * normalCoord r s.base + k) :
    ∃ m, m ∈ s.carrier ∧ m ∈ t.carrier ∧
      ((normalCoord r s.base : ℝ) < pointCoord r m ∧
        pointCoord r m < normalCoord r s.base + 1) ∧
      ∀ x, x ≠ s.plane → (normalCoord x f.base : ℝ) / M ≤ pointCoord x m ∧
        pointCoord x m ≤ ((normalCoord x f.base : ℝ) + 1) / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨P, b, hbf, hbg⟩ := exists_common_point hfv hgv
  set m₁ := ofCoord fun q => (normalCoord q b : ℝ) + if q = P then 1 / 2 else 0
  have hmq : ∀ x, pointCoord x ((M : ℝ)⁻¹ • m₁) = pointCoord x m₁ / M := fun x => by
    cases x <;> simp [pointCoord, div_eq_inv_mul]
  have hcoord : ∀ x, x ≠ s.plane → (normalCoord x f.base : ℝ) / M ≤
      pointCoord x ((M : ℝ)⁻¹ • m₁) ∧ pointCoord x ((M : ℝ)⁻¹ • m₁) ≤
        ((normalCoord x f.base : ℝ) + 1) / M := fun x hx => by
    have := pointCoord_mem_of_mem_carrier hbf x
    rw [if_neg ((isSubsquare_iff_coords.1 hf).1 ▸ hx)] at this
    rw [hmq]
    exact ⟨div_le_div_of_nonneg_right this.1 hM'.le, div_le_div_of_nonneg_right this.2 hM'.le⟩
  refine ⟨(M : ℝ)⁻¹ • m₁, smul_inv_mem_carrier hM hf hbf, smul_inv_mem_carrier hM hg hbg, ?_,
    hcoord⟩
  obtain ⟨h₁, h₂⟩ := hcoord r hr
  rw [hfr] at h₁ h₂
  push_cast at h₁ h₂
  rw [div_le_iff₀ hM'] at h₁
  rw [le_div_iff₀ hM'] at h₂
  have a₁ : (0 : ℝ) < k := by exact_mod_cast hk
  have a₂ : (k : ℝ) + 1 < M := by exact_mod_cast hk'
  constructor <;> nlinarith

/-- **Where a face of the other sign begins at the side of a column, no pass leaves it.** -/
theorem Layout.not_passes_of_edgeFace {K : Set Vertex} {S : Finset Vertex}
    {next : Equiv.Perm Vertex} (hac : ∀ w, IsAcuteAt L.sheets w) (h : L.IsSampledAt K S next)
    {s t t' : L.squares} (hpass : L.Passes S next s t) {up ut : Bool}
    (hsec : InSector L.sheets ((s : Square).cubeOn up) ((t' : Square).cubeOn ut))
    (hsign : L.sideFactor s up ≠ L.sideFactor t' ut) {σ τ : Bool × Bool} {r q : Plane} {ι : Bool}
    (hr : r ≠ (s : Square).plane) (hq : q ≠ (s : Square).plane) (hrq : r ≠ q)
    (hax : ∀ M k d : ℕ,
      normalCoord r (columnAt M s σ k d).base = M * normalCoord r (s : Square).base + k ∧
      (d < M → normalCoord q (columnAt M s σ k d).base =
        M * normalCoord q (s : Square).base + if ι then (d : ℤ) else M - 1 - d))
    (hedge : ∀ y ∈ (s : Square).carrier,
      pointCoord q y = normalCoord q (s : Square).base + (if ι then 0 else 1) →
        y ∈ (t' : Square).carrier)
    {k : ℕ} (hk : 0 < k) (hk' : k + 1 < M) {f g : (L.refined M).squares}
    (hf : (f : Square) = columnAt M s σ k 0) (hg : (g : Square) = columnAt M t τ k 0) :
    ¬(L.refined M).Passes (refinedCurve M S next) (refinedNext M h.curve) f g := by
  rintro ⟨u₁, v₁, -, hfv, hgv, -⟩
  obtain ⟨u₀, v₀, -, hsv, htv, honly⟩ := hpass
  have hst : (s : Square) ≠ t := fun e => by
    obtain rfl : s = t := Subtype.ext e
    omega
  have hM : 0 < M := by omega
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hsubf : IsSubsquare M s f := hf ▸ isSubsquare_columnAt σ (by omega) hM
  have hsubg : IsSubsquare M t g := hg ▸ isSubsquare_columnAt τ (by omega) hM
  obtain ⟨m, hms, hmt, hbr, hcoord⟩ := exists_inner_point hM hsubf hsubg
    (right_ne_zero_of_mul hfv) (right_ne_zero_of_mul (hgv.trans_ne (neg_ne_zero.2 hfv))) hr hk hk'
    (hf ▸ (hax M k 0).1)
  have hint := (pointCoord_eq_of_mem_inter hst hms hmt hbr.1 hbr.2 hms hmt).1
  -- the point is in the middle of the side of the column
  have hmt' : m ∈ (t' : Square).carrier := by
    refine hedge m hms ?_
    obtain ⟨i, hi, -⟩ := hint q hrq.symm
    obtain ⟨h₁, h₂⟩ := hcoord q hq
    rw [hf, (hax M k 0).2 hM, hi] at h₁ h₂
    rw [div_le_iff₀ hM'] at h₁
    rw [le_div_iff₀ hM'] at h₂
    have e₁ : ((M * normalCoord q (s : Square).base + if ι then ((0 : ℕ) : ℤ) else M - 1 - 0 : ℤ) :
        ℝ) ≤ (i * M : ℤ) := by push_cast at h₁ ⊢; exact h₁
    have e₂ : ((i * M : ℤ) : ℝ) ≤ ((M * normalCoord q (s : Square).base +
        (if ι then ((0 : ℕ) : ℤ) else M - 1 - 0) + 1 : ℤ) : ℝ) := by push_cast at h₂ ⊢; exact h₂
    have f₁ := Int.cast_le.1 e₁
    have f₂ := Int.cast_le.1 e₂
    have hM2 : (2 : ℤ) ≤ M := by omega
    rw [hi]
    cases ι <;> simp only [Bool.false_eq_true, if_false, if_true, Nat.cast_zero] at f₁ f₂ ⊢
    · have : i = normalCoord q (s : Square).base + 1 := by nlinarith
      rw [this]
      push_cast
      ring
    · have : i = normalCoord q (s : Square).base := by nlinarith
      rw [this, add_zero]
  have hne : (s : Square) ≠ t' := fun e => by
    obtain rfl : s = t' := Subtype.ext e
    obtain rfl := up_eq_of_inSector hac s.2 hsec
    exact hsign rfl
  obtain ⟨u, w, hu, hw, hiff⟩ := exists_edgeValue_of_faces hac hsec
    (fun e => hne (congrArg Subtype.val e)) hms hmt' hbr.1 hbr.2
  have heq : L.edgeValue t' u w = L.edgeValue s u w := by
    have hno : L.edgeValue t' u w ≠ -L.edgeValue s u w := fun e => hsign (hiff.2 e)
    have h₁ : ∀ x : L.squares, L.edgeValue x u w ≠ 0 →
        L.edgeValue x u w = 1 ∨ L.edgeValue x u w = -1 := fun x hx => edgeSign_eq_one_or hx
    rcases h₁ s hu with e₁ | e₁ <;> rcases h₁ t' hw with e₂ | e₂ <;> omega
  obtain ⟨b₁, hb₁, hor₁⟩ := edge_eq_of_mem hne (right_ne_zero_of_mul hu) (right_ne_zero_of_mul hw)
    hms hmt' hbr.1 hbr.2
  obtain ⟨b₂, hb₂, hor₂⟩ := edge_eq_of_mem hst (right_ne_zero_of_mul hsv)
    (right_ne_zero_of_mul (htv.trans_ne (neg_ne_zero.2 hsv))) hms hmt hbr.1 hbr.2
  obtain rfl : b₁ = b₂ :=
    ext_normalCoord fun x => Int.cast_injective ((hb₁ x).trans (hb₂ x).symm)
  have hval : L.edgeValue t' u₀ v₀ = L.edgeValue s u₀ v₀ := by
    rcases hor₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hor₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact heq
    · rw [edgeValue_swap, edgeValue_swap s, heq]
    · rw [edgeValue_swap, edgeValue_swap s, heq]
    · exact heq
  exact hne (congrArg Subtype.val (honly t' hval)).symm

open Classical in
/-- **The band rank and the crossings of a collar.**  In fine samplings of a placed sheet with
its rim opposite to a sign the rank keeps to bands of every width from three thirty-seconds to an
eighth of the mesh, the columns at straight indices fall, and every pass leaves from such a
column at rank `0`. -/
theorem HasOppositeRim.sampledBand (hrim : HasOppositeRim N a δ₁ L c₀ g) (hN : 0 < N)
    (hreg : L.IsRegular) (hg : IsPlacedSheet N κ L c₀ P φ e g) (ha : a = 1 ∨ a = -1)
    (hδ₁ : δ₁ ≤ 1 / 16) :
    HoldsForFineSamplings N L c₀ g fun M R δ l =>
      let slab := slabCubes N M L c₀ g R δ l
      32 ≤ M ∧ ∀ w : ℕ, 3 * M ≤ 32 * w → 8 * w ≤ M →
        ∀ c₁, SameRegion L.sheets c₀ (coarseCube M c₁) →
          let T := (L.refined M).splitRank slab (sheetAbove N M g l) c₁
          IsBandRank M w L.sheets T ∧
          (∀ K S next (h : L.IsSampledAt K S next), ∀ s t : L.squares, L.Passes S next s t →
            ∃ k, IsDeep M w k ∧ ∀ σ τ (f f' : (L.refined M).squares),
              (f : Square) = columnAt M s σ k 0 → (f' : Square) = columnAt M t τ k 0 →
                (L.refined M).Passes (refinedCurve M S next) (refinedNext M h.curve) f f' →
                  T f = 0 ∧ IsFallingColumn M w T s σ k ∧ IsFallingColumn M w T t τ k) ∧
          ∀ s ∈ L.sheets, ∀ σ (r : Plane) k, r ≠ s.plane →
            normalCoord r (columnAt M s σ k 0).base = M * normalCoord r s.base + k →
              IsStraightIndex M (normalCoord r s.base) k → IsFallingColumn M w T s σ k := by
  have hac := hreg.acute
  choose r q ι hr hq hrq hax using exists_column_axes
  let Q : Square × Bool → ℕ → ℝ → ℝ → ℝ × (Fin 3 → ℝ) → Prop := fun x M R δ l =>
    L.IsFaceOf c₀ x.1 x.2 →
      let T := fun f : Square => colourRank (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)
        (L.neg x.1 == x.2) (f.cubeOn x.2)
      (∀ w : ℕ, 3 * M ≤ 32 * w → ∀ f, IsDeepSubsquare M w x.1 f → T f = 0) ∧
      ∀ y : (Bool × Bool) × Bool,
        ¬(3 : ℤ) ∣ normalCoord (r x.1 y.1) x.1.base + (if y.2 then 1 else 0) →
        ∀ w k : ℕ, 8 * w ≤ M → k < M →
        |((k : ℝ) + 1 / 2) / M - (if y.2 then 1 else 0)| ∈ Icc (1 / 8 : ℝ) (3 / 16) →
        (∀ d < w, T (columnAt M x.1 y.1 k (d + 1)) ≤ T (columnAt M x.1 y.1 k d)) ∧
        (T (columnAt M x.1 y.1 k 0) = 0 ∨
          ∃ t : L.squares, ∃ ut, L.IsFaceOf c₀ t ut ∧
            InSector L.sheets (x.1.cubeOn x.2) ((t : Square).cubeOn ut) ∧
            L.sideFactor x.1 x.2 ≠ L.sideFactor t ut ∧ ∀ z ∈ x.1.carrier,
              pointCoord (q x.1 y.1) z =
                  normalCoord (q x.1 y.1) x.1.base + (if ι x.1 y.1 then 0 else 1) →
                z ∈ (t : Square).carrier)
  have hall : ∀ x ∈ L.squares ×ˢ (Finset.univ : Finset Bool),
      HoldsForFineSamplings N L c₀ g (Q x) := fun x _ => by
    by_cases hx : L.IsFaceOf c₀ x.1 x.2
    · obtain ⟨G, hG, -⟩ := hg.exists_cubeExtension hN hac hx.2
      refine ((hrim.deep_rank_eq_zero hN hac hg ha hδ₁ hx hG).and
        (HoldsForFineSamplings.forall fun y : {y : (Bool × Bool) × Bool //
          ¬(3 : ℤ) ∣ normalCoord (r x.1 y.1) x.1.base + (if y.2 then 1 else 0)} =>
            hrim.column_rank_le hN hac hg ha hδ₁ hx hG (hr x.1 y.1.1) (hq x.1 y.1.1)
              (hrq x.1 y.1.1) y.2 (hax x.1 y.1.1))).mono ?_
      exact fun M R δ l hd _ => ⟨hd.1, fun y hy => hd.2 ⟨y, hy⟩⟩
    · exact holdsForFineSamplings_of_forall 0 fun _ _ _ _ _ h => absurd h hx
  refine ((HoldsForFineSamplings.forall
    fun x : {x // x ∈ L.squares ×ˢ (Finset.univ : Finset Bool)} => hall x.1 x.2).and
    (holdsForFineSamplings_of_forall (Q := fun M _ _ _ => 32 ≤ M) 32 fun _ _ _ _ h => h)).mono ?_
  intro M R δ l ⟨hface, hM32⟩ slab
  refine ⟨hM32, fun w hw hw' c₁ hc => ?_⟩
  intro T
  have hM : 0 < M := by omega
  have hQ : ∀ s ∈ L.sheets, ∀ up, Q (s, up) M R δ l := fun s hs up =>
    hface ⟨(s, up), Finset.mem_product.2 ⟨hs, Finset.mem_univ up⟩⟩
  have hfall : ∀ s ∈ L.sheets, ∀ σ k, IsStraightIndex M (normalCoord (r s σ) s.base) k →
      IsFallingColumn M w T s σ k := fun s hs σ k hk => by
    obtain ⟨hkM, hi, hn, hwin⟩ := hk.exists_end
    refine ⟨hk.isDeep hw', fun d hd => ?_⟩
    simp only [T]
    rw [Layout.splitRank_subsquare hM hc hs (isSubsquare_columnAt σ hkM (show d + 1 < M by omega)),
      Layout.splitRank_subsquare hM hc hs (isSubsquare_columnAt σ hkM (show d < M by omega))]
    split_ifs with h₁ h₂
    exacts [((hQ s hs _ h₁).2 (σ, hi) hn w k hw' hkM hwin).1 d hd,
      ((hQ s hs _ h₂).2 (σ, hi) hn w k hw' hkM hwin).1 d hd, le_rfl]
  refine ⟨⟨fun s hs f hf => ?_, fun s hs σ => ?_⟩, fun K S next h s t hst => ?_, ?_⟩
  · simp only [T]
    rw [Layout.splitRank_subsquare hM hc hs hf.isSubsquare]
    split_ifs with h₁ h₂
    exacts [(hQ s hs _ h₁).1 w hw f hf, (hQ s hs _ h₂).1 w hw f hf, rfl]
  · obtain ⟨k, hk⟩ := exists_isStraightIndex hM32 (normalCoord (r s σ) s.base)
    exact ⟨k, hfall s hs σ k hk⟩
  · obtain ⟨u₀, v₀, hc₀, hsv, htv, honly⟩ := id hst
    obtain ⟨P₀, a₀, ha₀⟩ : ∃ (P : Plane) (a : Vertex), ∀ x,
        normalCoord x u₀ + normalCoord x v₀ = 2 * normalCoord x a + if x = P then 1 else 0 := by
      obtain ⟨P, e | e⟩ := exists_axis_of_adjacent
        (adjacent_of_boundary_ne_zero (right_ne_zero_of_mul hsv))
      exacts [⟨P, u₀, normalCoord_add_of_edge (.inl ⟨rfl, e⟩)⟩,
        ⟨P, v₀, normalCoord_add_of_edge (.inr ⟨rfl, e⟩)⟩]
    obtain ⟨k, hk⟩ := exists_isStraightIndex hM32 (normalCoord P₀ a₀)
    have hkdeep := hk.isDeep hw'
    refine ⟨k, hkdeep, fun σ τ f f' hf hf' hff => ?_⟩
    obtain ⟨u₁, v₁, -, hfv, hgv, -⟩ := id hff
    have hne : (s : Square) ≠ t := fun e => by
      obtain rfl : s = t := Subtype.ext e
      omega
    have hkM : k < M := by have := hkdeep.2; omega
    have hk0 : 0 < k := by have := hkdeep.1; omega
    have hk1 : k + 1 < M := by have := hkdeep.2; omega
    have hsubf : IsSubsquare M s f := hf ▸ isSubsquare_columnAt σ hkM hM
    have hsubg : IsSubsquare M t f' := hf' ▸ isSubsquare_columnAt τ hkM hM
    have hb₁ := right_ne_zero_of_mul hfv
    have hb₂ := right_ne_zero_of_mul (hgv.trans_ne (neg_ne_zero.2 hfv))
    have hbs := right_ne_zero_of_mul hsv
    have hbt := right_ne_zero_of_mul (htv.trans_ne (neg_ne_zero.2 hsv))
    -- both columns run along the edge of the pass
    have key : ∀ {x : Square} {ρ : Plane} {m}, m ∈ (s : Square).carrier → m ∈ (t : Square).carrier →
        (normalCoord ρ x.base : ℝ) < pointCoord ρ m ∧
          pointCoord ρ m < normalCoord ρ x.base + 1 →
        normalCoord ρ x.base = normalCoord P₀ a₀ := fun {x ρ m} hms hmt hb => by
      obtain ⟨a, hca, hor⟩ := edge_eq_of_mem hne hbs hbt hms hmt hb.1 hb.2
      have e := normalCoord_add_of_edge hor ρ
      rw [ha₀, if_pos rfl] at e
      have hρ := hca ρ
      rw [if_pos rfl] at hρ
      have hρ' : normalCoord ρ a = normalCoord ρ x.base := by exact_mod_cast hρ
      obtain rfl : ρ = P₀ := by
        by_contra hP
        rw [if_neg hP] at e
        omega
      rw [if_pos rfl] at e
      omega
    obtain ⟨m, hms, hmt, hb, -⟩ := exists_inner_point hM hsubf hsubg hb₁ hb₂ (hr _ σ) hk0 hk1
      (hf ▸ (hax _ σ M k 0).1)
    obtain ⟨m', hmt', hms', hb', -⟩ := exists_inner_point hM hsubg hsubf hb₂ hb₁
      (hr _ τ) hk0 hk1 (hf' ▸ (hax _ τ M k 0).1)
    have hks : IsStraightIndex M (normalCoord (r s σ) (s : Square).base) k :=
      (key hms hmt hb).symm ▸ hk
    refine ⟨?_, hfall s s.2 σ k hks, hfall t t.2 τ k ((key hms' hmt' hb').symm ▸ hk)⟩
    obtain ⟨-, hi, hn, hwin⟩ := hks.exists_end
    have zero : ∀ up, L.IsFaceOf c₀ s up → colourRank slab (sheetAbove N M g l)
        (L.neg s == up) ((columnAt M s σ k 0).cubeOn up) = 0 := fun up hs => by
      rcases ((hQ s s.2 up hs).2 (σ, hi) hn w k hw' hkM hwin).2 with
        hz | ⟨t', ut, -, hsec, hsign, hedge⟩
      · exact hz
      · exact absurd hff (Layout.not_passes_of_edgeFace hac h hst hsec hsign (hr _ σ) (hq _ σ)
          (hrq _ σ) (hax _ σ) hedge hk0 hk1 hf hf')
    simp only [T]
    rw [hf, Layout.splitRank_subsquare hM hc s.2 (isSubsquare_columnAt σ hkM hM)]
    split_ifs with h₁ h₂
    exacts [zero _ h₁, zero _ h₂, rfl]
  · intro s hs σ ρ k hρ hbase hk
    have hkdeep := hk.isDeep hw'
    have hthird : ∀ {p x y z : Plane}, z ≠ p → x ≠ p → y ≠ p → x ≠ y → z = x ∨ z = y := by
      intro p x y z
      cases p <;> cases x <;> cases y <;> cases z <;> simp
    rcases hthird hρ (hr s σ) (hq s σ) (hrq s σ) with rfl | rfl
    · exact hfall s hs σ k hk
    · rw [(hax s σ M k 0).2 hM] at hbase
      have := hkdeep.1
      have := hkdeep.2
      cases ι s σ <;> simp at hbase <;> omega

end FloerLinks.Lattice

end
