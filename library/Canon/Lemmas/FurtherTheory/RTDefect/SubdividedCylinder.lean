/-
The cylinder on an object with one end subdivided.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.PictureBordism
import Canon.Lemmas.DefectTQFT.PL.FullSubcomplexRefinement
import Canon.Lemmas.FurtherTheory.RTDefect.SelfDrawing
import Canon.Lemmas.SimplicialComplex.LinearImage

/-!
# Cylinders with a subdivided end

If an object subdivides another, the cylinder on the coarse one with one end subdivided is a
bordism between the two.  Its complex is a subdivision of the cylinder, linear on simplices, so
it triangulates whatever the cylinder triangulates.

## Main results

* `FurtherTheory.RTDefect.exists_subdividedPrism`: the complex.
-/

open Set Filter Topology DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Prebordism

noncomputable section

universe u

namespace FurtherTheory.RTDefect

variable {n : ℕ} {D : DefectTQFT.DefectData.{u} n} {N N' : DefectObj D}

/-- The cylinder on an object with its level `lo` subdivided and its level `hi` kept: a complex
that maps to the cylinder linearly on simplices, without new vertices off these levels. -/
theorem exists_subdividedPrism {gE : ℕ → ℕ → ℝ} (e : N'.complex.Space ≃ N.complex.Space)
    (he : ∀ x, (e x).1 = evalAt N'.complex gE x) {lo hi : ℕ}
    (hends : lo = 0 ∧ hi = 2 ∨ lo = 2 ∧ hi = 0) :
    ∃ (R : StratifiedComplex D.Label 0) (g : ℕ → ℕ → ℝ) (E : Iso R (prism N.complex))
      (f f₂ : ℕ → ℕ), (∀ x, (E.toHomeomorph x).1 = evalAt R g x) ∧
      Set.InjOn f N'.complex.vertices ∧ Set.InjOn f₂ N.complex.vertices ∧
      (∀ s ∈ N'.complex.faces, s.image f ∈ R.faces) ∧
      (∀ s ∈ N.complex.faces, s.image f₂ ∈ R.faces) ∧
      Disjoint (f '' N'.complex.vertices) (f₂ '' N.complex.vertices) ∧
      (∀ (x : N'.complex.Space) (y : R.Space), y.1 = markPoint f N'.complex.vertexFinset x.1 →
        (E.toHomeomorph y).1 = markPoint (3 * · + lo) N.complex.vertexFinset (e x).1) ∧
      (∀ (x : N.complex.Space) (y : R.Space), y.1 = markPoint f₂ N.complex.vertexFinset x.1 →
        (E.toHomeomorph y).1 = markPoint (3 * · + hi) N.complex.vertexFinset x.1) ∧
      ∀ v ∈ R.vertices, v ∉ f '' N'.complex.vertices → v ∉ f₂ '' N.complex.vertices →
        ∃ u ∈ N.complex.vertices, g v = Pi.single (3 * u + 1) 1 := by
  classical
  have hinjlev : ∀ (k : ℕ) (s : Set ℕ), Set.InjOn (fun v => 3 * v + k) s := fun k _ a _ b _ h => by
    simp only at h; omega
  have hlab : ∀ {k : ℕ}, k = 0 ∨ k = 2 → ∀ (M : DefectObj D), ∀ s ∈ M.complex.faces,
      (prism M.complex).label (s.image (3 * · + k)) = M.complex.label s := by
    rintro k (rfl | rfl) M
    exacts [(hasEnds_cylinder M).label_in, (hasEnds_cylinder M).label_out]
  have hlo02 : lo = 0 ∨ lo = 2 := hends.imp And.left And.left
  have hhi02 : hi = 0 ∨ hi = 2 := hends.symm.imp And.right And.right
  have hlev : lo < 3 ∧ hi < 3 ∧ lo ≠ hi ∧ lo ≠ 1 ∧ hi ≠ 1 := by omega
  let Q := prism N.complex
  have hQdef : Q = prism N.complex := rfl
  have hsub : ∀ {K : StratifiedComplex D.Label 1} {s}, s ∈ K.faces → (s : Set ℕ) ⊆ K.vertices :=
    fun hs v hv => mem_vertices_of_mem hs hv
  -- the vertices of the subdivision are points of the object
  have hvert : ∀ v ∈ N'.complex.vertices, ∃ x : N'.complex.Space,
      x.1 = Pi.single v 1 ∧ (e x).1 = gE v := fun v hv => by
    refine ⟨⟨(Pi.single v 1 : ℕ → ℝ), mem_points_of_mem_faces (s := {v}) hv
      (fun j => by by_cases h : j = v <;> simp [h])
      (fun j hj => Pi.single_eq_of_ne (by simpa using hj) _) (by simp)⟩, rfl, ?_⟩
    rw [he]
    exact evalAt_single_point gE _ rfl
  let bot : (ℕ → ℝ) → ℕ → ℝ := markPoint (3 * · + lo) N.complex.vertexFinset
  have hbot_inj : ∀ {z z' : N.complex.Space}, bot z.1 = bot z'.1 → z = z' := fun {z z'} h => by
    refine Subtype.ext (funext fun v => ?_)
    by_cases hv : v ∈ N.complex.vertexFinset
    · have := congrFun h (3 * v + lo)
      simp only [bot] at this
      rwa [markPoint_apply (hinjlev lo _) hv, markPoint_apply (hinjlev lo _) hv] at this
    · rw [z.2.2.1 v hv, z'.2.2.1 v hv]
  -- the subdivided level
  let Φ : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    ∑ v ∈ N'.complex.vertexFinset, (LinearMap.proj v).smulRight (bot (gE v))
  have hΦ : ∀ x : N'.complex.Space, Φ x.1 = bot (e x).1 := fun x => by
    funext u
    simp only [Φ, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bot, markPoint, he, evalAt, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hΦsingle : ∀ v ∈ N'.complex.vertices, Φ (Pi.single v 1) = bot (gE v) := fun v hv => by
    obtain ⟨x, hx, hex⟩ := hvert v hv
    rw [← hx, hΦ, hex]
  have hΦinj : Set.InjOn Φ N'.complex.realisation.space := by
    rw [space_realisation]
    intro x hx y hy hxy
    rw [hΦ ⟨x, hx⟩, hΦ ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val (e.injective (hbot_inj hxy))
  set T := N'.complex.realisation.imageOfInjOn Φ hΦinj with hTdef
  let gM : ℕ → ℕ → ℝ := fun v => bot (gE v)
  have hgMT : ∀ s ∈ N'.complex.faces, s.image gM ∈ T.faces := fun s hs =>
    (Geometry.SimplicialComplex.mem_faces_imageOfInjOn _ _ _).2
      ⟨_, mem_faces_realisation.2 ⟨s, hs, rfl⟩, by
      rw [Finset.image_image]
      exact Finset.image_congr fun v hv => hΦsingle v (hsub hs hv)⟩
  let V : Set (ℕ → ℝ) := {x | ∃ k, k % 3 = lo ∧ x = Pi.single k 1}
  have hV : ∀ {k : ℕ}, (Pi.single k 1 : ℕ → ℝ) ∈ V ↔ k % 3 = lo := fun {k} =>
    ⟨fun ⟨l, hl, e⟩ => single_injective e ▸ hl, fun hk => ⟨k, hk, rfl⟩⟩
  have hcoe : ∀ (t : Finset ℕ), (↑(t.image fun k => (Pi.single k 1 : ℕ → ℝ)) : Set (ℕ → ℝ)) ⊆ V ↔
      ∀ k ∈ t, k % 3 = lo := fun t => by
    simp only [Finset.coe_image, Set.image_subset_iff]
    exact ⟨fun h k hk => hV.1 (h hk), fun h k hk => hV.2 (h k hk)⟩
  have hbotface : ∀ t ∈ N.complex.faces, t.image (3 * · + lo) ∈ Q.faces := fun t ht =>
    (congrArg Option.isSome (hlab hlo02 N t ht)).trans ht
  have href : ∀ τ ∈ T.faces, ∃ s ∈ Q.realisation.faces, (↑s : Set (ℕ → ℝ)) ⊆ V ∧
      convexHull ℝ (τ : Set (ℕ → ℝ)) ⊆ convexHull ℝ (s : Set (ℕ → ℝ)) := fun τ hτ => by
    obtain ⟨σ, hσ, rfl⟩ := (Geometry.SimplicialComplex.mem_faces_imageOfInjOn _ _ _).1 hτ
    obtain ⟨s, hs, rfl⟩ := mem_faces_realisation.1 hσ
    have hk : (0 : ℝ) < (s.card : ℝ)⁻¹ :=
      inv_pos.2 (by exact_mod_cast Finset.card_pos.2 (nonempty_of_mem_faces hs))
    obtain ⟨c, hc⟩ : ∃ c : N'.complex.Space,
        (e c).1 = ∑ v ∈ s, (s.card : ℝ)⁻¹ • gE v := by
      refine ⟨⟨fun v => if v ∈ s then (s.card : ℝ)⁻¹ else 0, mem_points_of_mem_faces hs
        (fun v => by split_ifs; exacts [hk.le, le_rfl]) (fun v hv => if_neg hv)
        ((Finset.sum_congr rfl fun v hv => if_pos hv).trans (by
          rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (inv_pos.1 hk).ne']))⟩, ?_⟩
      rw [he, evalAt_eq_sum _ gE _ (subset_vertexFinset hs) (fun v hv => by
        rw [← ne_zero_iff_mem_support] at hv
        by_contra hvs
        exact hv (if_neg hvs))]
      exact Finset.sum_congr rfl fun v hv => by simp [hv]
    have hpts : ∀ v ∈ s, gE v ∈ N.complex.points := fun v hv => by
      obtain ⟨x, -, hx⟩ := hvert v (hsub hs hv)
      exact hx ▸ (e x).2
    set t := N.complex.support (e c).1 with ht
    have hst : ∀ v ∈ s, N.complex.support (gE v) ⊆ t := fun v hv => by
      rw [ht, hc, support_sum_smul (fun _ _ => hk) hpts]
      exact Finset.subset_biUnion_of_mem (fun v => N.complex.support (gE v)) hv
    refine ⟨(t.image (3 * · + lo)).image fun k => (Pi.single k 1 : ℕ → ℝ),
      mem_faces_realisation.2 ⟨_, hbotface t (e c).2.2.2.1, rfl⟩, (hcoe _).2 fun k hk' => by
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hk'
        omega, convexHull_min ?_ (convex_convexHull ℝ _)⟩
    intro y hy
    simp only [Finset.coe_image, Set.mem_image, exists_exists_and_eq_and] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    rw [hΦsingle v (hsub hs hv)]
    refine mem_convexHull_single.2 ⟨fun p => Finset.sum_nonneg fun u _ => (hpts v hv).1 u,
      fun p hp => Finset.sum_eq_zero fun u hu => by_contra fun h0 => hp ?_, ?_⟩
    · exact Finset.mem_image.2 ⟨u, hst v hv (mem_support.2 ⟨(Finset.mem_filter.1 hu).1, h0⟩),
        (Finset.mem_filter.1 hu).2⟩
    · rw [Finset.sum_image (hinjlev lo _)]
      have htV : t ⊆ N.complex.vertexFinset := Finset.filter_subset _ _
      rw [Finset.sum_congr rfl fun u hu => markPoint_apply (hinjlev lo _) (htV hu) (w := gE v)]
      exact sum_eq_one N.complex ⟨_, hpts v hv⟩ htV (hst v hv)
  obtain ⟨K', hK', hK'fin, hK'sp⟩ := Q.realisation.exists_fill T (finite_faces_realisation _)
    (Geometry.SimplicialComplex.finite_faces_imageOfInjOn _ _ _ (finite_faces_realisation _)) V
    (fun x ⟨σ, hσ, hσV, hx⟩ => by
      obtain ⟨t, ht, rfl⟩ := mem_faces_realisation.1 hσ
      obtain ⟨hx0, hxt, hx1⟩ := mem_convexHull_single.1 hx
      have hk := (hcoe t).1 hσV
      rw [hTdef, Geometry.SimplicialComplex.space_imageOfInjOn, space_realisation]
      -- the projection to the object
      let t' := t.image (· / 3)
      have ht' : t'.image (3 * · + lo) = t := by
        rw [Finset.image_image]
        exact (Finset.image_congr fun k hkt => show 3 * (k / 3) + lo = id k by
          have := hk k hkt; simp only [id]; omega).trans Finset.image_id
      have hQt : t' ∈ N.complex.faces := by
        have := ht
        simp only [hQdef, mem_faces, prism, prismLabel] at this
        split_ifs at this with h
        · exact this
        · simp at this
      obtain ⟨z, -, hz⟩ :=
        exists_point_markPoint hQt (w := fun v => x (3 * v + lo)) (fun v => hx0 _)
        ((Finset.sum_image (f := x) (hinjlev lo _)).symm.trans (by rw [ht']; exact hx1))
      refine ⟨(e.symm z).1, (e.symm z).2, ?_⟩
      rw [hΦ, e.apply_symm_apply]
      show markPoint (3 * · + lo) N.complex.vertexFinset z.1 = x
      rw [hz]
      funext p
      rw [markPoint]
      by_cases hp : p ∈ t
      · rw [← ht'] at hp
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
        rw [Finset.sum_filter, Finset.sum_eq_single_of_mem v hv fun b _ hb =>
          if_neg fun e => hb (by omega), if_pos rfl]
      · rw [hxt p hp, Finset.sum_eq_zero fun v hv => absurd (ht' ▸ Finset.mem_image.2
          ⟨v, (Finset.mem_filter.1 hv).1, (Finset.mem_filter.1 hv).2⟩) hp])
    href
  obtain ⟨R, g, E, hgR, hRf, hRon, hE⟩ :=
    exists_iso_of_triangulation Q K' hK'fin (hK'sp.trans (space_realisation _))
  -- the subdivided end
  have hfill : ∀ s ∈ N'.complex.faces, s.image gM ∈ K'.faces := fun s hs => by
    rw [hK']
    obtain ⟨σ, hσ, hσV, hτσ⟩ := href _ (hgMT s hs)
    refine ⟨Finset.image_nonempty.2 (nonempty_of_mem_faces hs), _, ∅, σ,
      (Finset.union_empty _).symm, .inr (hgMT s hs), hσ, Finset.empty_subset _, by simp, ?_⟩
    rwa [Finset.filter_true_of_mem fun v hv => hσV (Finset.mem_coe.2 hv)]
  have hgM : Set.InjOn gM N'.complex.vertices := fun a ha b hb hab => by
    obtain ⟨x, hx, hxe⟩ := hvert a ha
    obtain ⟨y, hy, hye⟩ := hvert b hb
    have := e.injective (hbot_inj (z := e x) (z' := e y) (by rw [hxe, hye]; exact hab))
    exact single_injective (hx.symm.trans ((congrArg Subtype.val this).trans hy))
  obtain ⟨f, hf, hgf, hfR, hplace⟩ :=
    exists_marking hgR hgM fun s hs => hRon _ (hfill s hs)
  -- the other end
  let gN : ℕ → ℕ → ℝ := fun u => Pi.single (3 * u + hi) 1
  have hfillN : ∀ t ∈ N.complex.faces, t.image gN ∈ K'.faces := fun t ht => by
    rw [hK']
    refine ⟨Finset.image_nonempty.2 (nonempty_of_mem_faces ht), ∅, _, t.image gN,
      (Finset.empty_union _).symm, .inl rfl, mem_faces_realisation.2 ⟨_,
        (congrArg Option.isSome (hlab hhi02 N t ht)).trans ht, ?_⟩,
      subset_rfl, fun v hv => ?_, by simp⟩
    · rw [Finset.image_image]
      rfl
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hv
      rw [hV]
      omega
  have hgN : Set.InjOn gN N.complex.vertices := fun a _ b _ hab => by
    have := single_injective hab
    omega
  obtain ⟨f₂, hf₂, hgf₂, hf₂R, hplace₂⟩ :=
    exists_marking hgR hgN fun t ht => hRon _ (hfillN t ht)
  refine ⟨R, g, E, f, f₂, hE, hf, hf₂, hfR, hf₂R, ?_, fun x y hy => ?_, fun x y hy => ?_, ?_⟩
  · refine Set.disjoint_left.2 fun i ⟨a, ha, hai⟩ ⟨b, hb, hbi⟩ => ?_
    have he' : gM a = gN b := by rw [← hgf a ha, ← hgf₂ b hb, hai, hbi]
    have := congrFun he' (3 * b + hi)
    simp only [gM, gN, bot, markPoint, Pi.single_eq_same] at this
    rw [Finset.sum_eq_zero fun u hu => absurd (Finset.mem_filter.1 hu).2 (by omega)] at this
    exact zero_ne_one this
  · rw [hE, hplace x y hy]
    refine Eq.trans ?_ (hΦ x)
    simp only [Φ, evalAt, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
    exact rfl
  · rw [hE, hplace₂ x y hy]
    funext p
    simp only [gN, evalAt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, markPoint,
      Finset.sum_filter, Pi.single_apply, mul_ite, mul_one, mul_zero]
    exact Finset.sum_congr rfl fun v _ => if_congr eq_comm rfl rfl
  · intro v hv hv₁ hv₂
    have hgv : ({g v} : Finset (ℕ → ℝ)) ∈ K'.faces := by simpa using hRf {v} hv
    rw [hK'] at hgv
    obtain ⟨-, τ, r, σ, hτr, hτ, hσ, hrσ, hrV, -⟩ := hgv
    rcases Finset.mem_union.1 (hτr ▸ Finset.mem_singleton_self (g v)) with hgτ | hgr
    · rcases hτ with rfl | hτ
      · simp at hgτ
      obtain ⟨_, hσ', rfl⟩ := (Geometry.SimplicialComplex.mem_faces_imageOfInjOn _ _ _).1 hτ
      obtain ⟨s, hs, rfl⟩ := mem_faces_realisation.1 hσ'
      obtain ⟨_, hy, hyv⟩ := Finset.mem_image.1 hgτ
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      have hav := hsub hs ha
      have hfa : f a ∈ R.vertices :=
        mem_vertices_of_mem (hfR _ hs) (Finset.mem_image_of_mem f ha)
      exact absurd ⟨a, hav, hgR hfa hv ((hgf a hav).trans
        ((hΦsingle a hav).symm.trans hyv))⟩ hv₁
    · obtain ⟨q, hq, rfl⟩ := mem_faces_realisation.1 hσ
      obtain ⟨k, hk, hkv⟩ := Finset.mem_image.1 (hrσ hgr)
      have hk0 : k % 3 ≠ lo := fun h0 => hrV _ hgr (hkv ▸ hV.2 h0)
      have hkN : k / 3 ∈ N.complex.vertices :=
        mem_vertices_prism.1 (mem_vertices_of_mem hq hk)
      by_cases hk2 : k % 3 = hi
      · have hfk : f₂ (k / 3) ∈ R.vertices :=
          mem_vertices_of_mem (hf₂R _ hkN)
            (Finset.mem_image_of_mem f₂ (Finset.mem_singleton_self _))
        refine absurd ⟨_, hkN, hgR hfk hv ((hgf₂ _ hkN).trans ?_)⟩ hv₂
        rw [← hkv]
        simp only [gN, show 3 * (k / 3) + hi = k by omega]
      · exact ⟨k / 3, hkN, by rw [← hkv, show 3 * (k / 3) + 1 = k by omega]⟩

end FurtherTheory.RTDefect

end
