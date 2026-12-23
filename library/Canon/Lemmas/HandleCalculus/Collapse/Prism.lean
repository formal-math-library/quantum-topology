/-
Collapses of prisms.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Image
import Canon.Lemmas.HandleCalculus.Collapse.Trail

/-!
# Prisms

The region between two heights over a polyhedron transverse to a direction collapses onto its
bottom and the columns over any part.  If `P` collapses onto `Q`, a prism on `P` collapses onto
its two ends together with the prism on `Q`.

* `HandleCalculus.prism`: prisms.
* `HandleCalculus.polyhedronCollapses_between`: regions between two heights.
* `HandleCalculus.polyhedronCollapses_prism`, `HandleCalculus.polyhedronCollapses_prism_ends`: the
  two collapses of prisms.
-/

open Set Geometry Geometry.SimplicialComplex

namespace HandleCalculus

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The prism on `Z` in the direction `d` between the levels `a` and `b`. -/
def prism (Z : Set E) (d : E) (a b : ℝ) : Set E :=
  {z | ∃ x ∈ Z, ∃ t ∈ Icc a b, z = x + t • d}

/-- The prism on a union is the union of the prisms. -/
theorem prism_union (Z Z' : Set E) (d : E) (a b : ℝ) :
    prism (Z ∪ Z') d a b = prism Z d a b ∪ prism Z' d a b := by
  ext z
  simp only [prism, mem_union, mem_ofPred_eq, or_and_right, exists_or]

/-- The prism is monotone in its base. -/
theorem prism_mono {Z Z' : Set E} (h : Z ⊆ Z') (d : E) (a b : ℝ) :
    prism Z d a b ⊆ prism Z' d a b :=
  fun _ ⟨x, hx, ht⟩ => ⟨x, h hx, ht⟩

/-- A level of a prism is the translate of its base. -/
theorem image_add_subset_prism {Z : Set E} {d : E} {a b t : ℝ} (ht : t ∈ Icc a b) :
    (· + t • d) '' Z ⊆ prism Z d a b := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hx, t, ht, rfl⟩

/-- The union of two finite complexes has a finite triangulation. -/
theorem exists_union_triangulation {T₁ T₂ : SimplicialComplex ℝ E} (h₁ : T₁.faces.Finite)
    (h₂ : T₂.faces.Finite) :
    ∃ T : SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = T₁.space ∪ T₂.space := by
  classical
  obtain ⟨M, A, hM, hMsp, -⟩ := exists_common_triangulation
    (fun b : Bool => if b then T₁ else T₂) fun b => by cases b <;> simpa
  refine ⟨M, hM, hMsp.trans (Set.ext fun x => ?_)⟩
  simp [mem_iUnion, or_comm]

/-- A translate of a finite complex. -/
theorem exists_translate_triangulation (T : SimplicialComplex ℝ E) (hT : T.faces.Finite)
    (v : E) :
    ∃ T' : SimplicialComplex ℝ E, T'.faces.Finite ∧ T'.space = (· + v) '' T.space := by
  classical
  obtain ⟨img, himg, -⟩ := exists_imageComplex T (· + v) (add_left_injective v).injOn
    fun _ _ => ⟨AffineMap.id ℝ E + AffineMap.const ℝ E v, fun _ _ => rfl⟩
  refine ⟨img T, ?_, (himg T subset_rfl).2⟩
  rw [(himg T subset_rfl).1]
  exact hT.image _

/-- **Regions between two heights** over a complex transverse to `d` collapse onto their bottom
and the columns over any polyhedron in the complex. -/
theorem polyhedronCollapses_between (T TY : SimplicialComplex ℝ E) (hT : T.faces.Finite)
    (hTY : TY.faces.Finite) (hY : TY.space ⊆ T.space) (d : E) (lo hi : E → ℝ)
    (hlo : ∀ c ∈ T.faces, ∃ g : E →ᵃ[ℝ] ℝ, EqOn lo g (convexHull ℝ (c : Set E)))
    (hhi : ∀ c ∈ T.faces, ∃ g : E →ᵃ[ℝ] ℝ, EqOn hi g (convexHull ℝ (c : Set E)))
    (hle : ∀ x ∈ T.space, lo x ≤ hi x)
    (hd : ∀ x ∈ T.space, ∀ x' ∈ T.space, ∀ t : ℝ, x + t • d = x' → t = 0) :
    PolyhedronCollapses {z | ∃ x ∈ T.space, ∃ t ∈ Icc (lo x) (hi x), z = x + t • d}
      {z | ∃ x ∈ T.space, ∃ t ∈ Icc (lo x) (hi x), (t = lo x ∨ x ∈ TY.space) ∧
        z = x + t • d} := by
  classical
  obtain ⟨H, A, -, hH, hHsp, href, hA⟩ := exists_adapted_subdivision (fun _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) T hT trivial (fun _ : Unit => TY) fun _ => hTY
  have hK : (A ()).space = TY.space := (hA ()).2.1.trans (inter_eq_right.2 hY)
  have haff : ∀ f : E → ℝ, (∀ c ∈ T.faces, ∃ g : E →ᵃ[ℝ] ℝ, EqOn f g (convexHull ℝ (c : Set E))) →
      ∀ c ∈ H.faces, ∃ g : E →ᵃ[ℝ] ℝ, EqOn f g (convexHull ℝ (c : Set E)) := fun f hf c hc => by
    obtain ⟨u, hu, hcu⟩ := href c hc
    exact (hf u hu).imp fun _ hg => hg.mono hcu
  obtain ⟨S, B, hS, hSsp, hBsp, -, -, -, -, hcol⟩ := exists_staircase H (A ()) hH (hA ()).1 d lo hi
    (haff lo hlo) (haff hi hhi) (fun v hv => hle v (hHsp ▸ vertices_subset_space hv))
    (hHsp.symm ▸ hd)
  rw [hHsp] at hSsp
  rw [hHsp, hK] at hBsp
  exact ⟨S, B, hS, hSsp, hBsp, hcol⟩

/-- **Prisms** collapse onto their bottom and the prism on any polyhedron in the base. -/
theorem polyhedronCollapses_prism (T TY : SimplicialComplex ℝ E) (hT : T.faces.Finite)
    (hTY : TY.faces.Finite) (hY : TY.space ⊆ T.space) (d : E) {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ T.space, ∀ x' ∈ T.space, ∀ t : ℝ, x + t • d = x' → t = 0) :
    PolyhedronCollapses (prism T.space d a b)
      ((· + a • d) '' T.space ∪ prism TY.space d a b) := by
  convert polyhedronCollapses_between T TY hT hTY hY d (fun _ => a) (fun _ => b)
    (fun _ _ => ⟨AffineMap.const ℝ E a, fun _ _ => rfl⟩)
    (fun _ _ => ⟨AffineMap.const ℝ E b, fun _ _ => rfl⟩) (fun _ _ => hab) hd using 1
  · rfl
  · ext z
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, t, ht, rfl⟩)
      · exact ⟨x, hx, a, left_mem_Icc.2 hab, Or.inl rfl, rfl⟩
      · exact ⟨x, hY hx, t, ht, Or.inr hx, rfl⟩
    · rintro ⟨x, hx, t, ht, rfl | hxY, rfl⟩
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨x, hxY, t, ht, rfl⟩

/-- A prism on a finite complex has a finite triangulation. -/
theorem exists_prism_triangulation (T : SimplicialComplex ℝ E) (hT : T.faces.Finite) (d : E)
    {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ T.space, ∀ x' ∈ T.space, ∀ t : ℝ, x + t • d = x' → t = 0) :
    ∃ T' : SimplicialComplex ℝ E, T'.faces.Finite ∧ T'.space = prism T.space d a b := by
  obtain ⟨S, -, hS, hSsp, -, -⟩ := polyhedronCollapses_prism T T hT hT subset_rfl d hab hd
  exact ⟨S, hS, hSsp⟩

/-- **Products.** If `P` collapses onto `Q` and an affine height vanishes on `P` and rises at unit
rate along `d`, the prism on `P` collapses onto its two ends and the prism on `Q`. -/
theorem polyhedronCollapses_prism_ends {P Q : Set E} (h : PolyhedronCollapses P Q) (d : E)
    (φ : E →ᵃ[ℝ] ℝ) (hφP : ∀ x ∈ P, φ x = 0) (hφd : φ.linear d = 1) {a b : ℝ} (hab : a ≤ b) :
    PolyhedronCollapses (prism P d a b)
      ((· + a • d) '' P ∪ (· + b • d) '' P ∪ prism Q d a b) := by
  classical
  obtain ⟨S, L, hS, rfl, rfl, hcol⟩ := h
  have hφ : ∀ (x v : E) (t : ℝ), φ (x + t • v) = φ x + t * φ.linear v := fun x v t => by
    rw [add_comm x, ← vadd_eq_add, AffineMap.map_vadd, map_smul, vadd_eq_add, add_comm,
      smul_eq_mul]
  induction hcol using Relation.ReflTransGen.head_induction_on with
  | refl =>
    obtain ⟨T', hT', hsp⟩ := exists_prism_triangulation L hS d hab fun x hx x' hx' t e => by
      have h := congrArg φ e
      rw [hφ, hφP x hx, hφP x' hx', hφd] at h
      simpa using h
    rw [union_eq_self_of_subset_left (union_subset
      (image_add_subset_prism (left_mem_Icc.2 hab))
      (image_add_subset_prism (right_mem_Icc.2 hab))), ← hsp]
    exact polyhedronCollapses_refl T' hT'
  | @head S S₁ hstep hrest ih =>
    obtain ⟨σ, dir, ℓ, F, hσ, hLS, -, hSsp, htr, hℓ, hsweep, -⟩ := exists_horn hstep
    have hS₁ : S₁.faces.Finite := hS.subset hLS
    have hS₁P : S₁.space ⊆ S.space := hSsp ▸ subset_union_left
    have hih := ih hS₁ fun x hx => hφP x (hS₁P hx)
    have hσP : convexHull ℝ (σ : Set E) ⊆ S.space := hSsp ▸ subset_union_right
    set Z := S₁.space ∩ convexHull ℝ (σ : Set E) with hZ
    by_cases h0 : ∀ x ∈ Z, ℓ x = 0
    · have heq : S.space = S₁.space := by
        rw [hSsp, union_eq_left]
        intro y hy
        rw [← hsweep] at hy
        obtain ⟨x, hx, t, ht, rfl⟩ := hy
        rw [h0 x hx] at ht
        simpa [le_antisymm ht.2 ht.1] using hx.1
      rwa [heq]
    push Not at h0
    obtain ⟨x₀, hx₀, hℓx₀⟩ := h0
    have hφdir : φ.linear dir = 0 := by
      have h := hφP _ (hσP (hsweep.subset ⟨x₀, hx₀, ℓ x₀, ⟨hℓ x₀ hx₀, le_rfl⟩, rfl⟩))
      rw [hφ, hφP x₀ (hσP hx₀.2), zero_add] at h
      exact (mul_eq_zero.1 h).resolve_left hℓx₀
    -- two points of prisms are equal when their feet and levels are
    have huniq : ∀ x ∈ S.space, ∀ x' ∈ S.space, ∀ s s' : ℝ, x + s • d = x' + s' • d →
        s = s' ∧ x = x' := fun x hx x' hx' s s' e => by
      have h := congrArg φ e
      rw [hφ, hφ, hφP x hx, hφP x' hx', hφd, mul_one, mul_one, zero_add, zero_add] at h
      exact ⟨h, by rw [h] at e; exact add_right_cancel e⟩
    have htrd : ∀ x ∈ S.space, ∀ x' ∈ S.space, ∀ t : ℝ, x + t • d = x' → t = 0 :=
      fun x hx x' hx' t e => (huniq x hx x' hx' t 0 (by simpa using e)).1
    let H₀ : SimplicialComplex ℝ E := restrictFaces S₁
      (fun s => convexHull ℝ (s : Set E) ⊆ convexHull ℝ (σ : Set E))
      fun _ _ hts hs => (convexHull_mono (Finset.coe_subset.2 hts)).trans hs
    have hH₀ : H₀.space = Z :=
      space_restrictFaces_convexHull hσ hLS fun s hs => ⟨s, hs, subset_rfl⟩
    have hH₀f : H₀.faces.Finite := hS₁.subset fun _ hs => hs.1
    have hZP : Z ⊆ S.space := inter_subset_left.trans hS₁P
    obtain ⟨TP, hTP, hTPsp⟩ := exists_prism_triangulation H₀ hH₀f d hab
      (fun x hx x' hx' => htrd x (hZP (hH₀ ▸ hx)) x' (hZP (hH₀ ▸ hx')))
    rw [hH₀] at hTPsp
    obtain ⟨Ta, hTa, hTasp⟩ := exists_translate_triangulation H₀ hH₀f (a • d)
    obtain ⟨Tb, hTb, hTbsp⟩ := exists_translate_triangulation H₀ hH₀f (b • d)
    obtain ⟨TE, hTE, hTEsp⟩ := exists_union_triangulation hTa hTb
    rw [hTasp, hTbsp, hH₀] at hTEsp
    have hEP : TE.space ⊆ TP.space := by
      rw [hTEsp, hTPsp]
      exact union_subset (image_add_subset_prism (left_mem_Icc.2 hab))
        (image_add_subset_prism (right_mem_Icc.2 hab))
    let π : E →ᵃ[ℝ] E :=
      AffineMap.id ℝ E - (LinearMap.toSpanSingleton ℝ E d).toAffineMap.comp φ
    have hπ : ∀ x ∈ S.space, ∀ s : ℝ, π (x + s • d) = x := fun x hx s => by
      simp [π, hφ, hφP x hx, hφd]
    have hlevel : ∀ z ∈ TP.space, ∀ z' ∈ TP.space, ∀ t : ℝ, z + t • dir = z' → t = 0 := by
      rw [hTPsp]
      rintro _ ⟨x, hx, s, -, rfl⟩ _ ⟨x', hx', s', -, rfl⟩ t e
      have h := congrArg φ e
      rw [hφ, hφ, hφ, hφP x (hZP hx), hφP x' (hZP hx'), hφd, hφdir] at h
      obtain rfl : s = s' := by simpa using h
      exact htr x hx x' hx' t (add_right_cancel (b := s • d) (by rw [← e]; abel))
    have h1 : PolyhedronCollapses (prism (convexHull ℝ (σ : Set E)) d a b)
        (prism Z d a b ∪ ((· + a • d) '' convexHull ℝ (σ : Set E) ∪
          (· + b • d) '' convexHull ℝ (σ : Set E))) := by
      convert polyhedronCollapses_between TP TE hTP hTE hEP dir (fun _ => 0) (fun z => ℓ (π z))
        (fun _ _ => ⟨AffineMap.const ℝ E 0, fun _ _ => rfl⟩)
        (fun _ _ => ⟨ℓ.comp π, fun _ _ => rfl⟩)
        (fun z hz => by
          rw [hTPsp] at hz
          obtain ⟨x, hx, s, -, rfl⟩ := hz
          rw [hπ x (hZP hx)]
          exact hℓ x hx) hlevel using 1
      · ext z
        rw [hTPsp, ← hsweep]
        constructor
        · rintro ⟨_, ⟨x, hx, t, ht, rfl⟩, s, hs, rfl⟩
          exact ⟨_, ⟨x, hx, s, hs, rfl⟩, t, by rwa [hπ x (hZP hx)], add_right_comm _ _ _⟩
        · rintro ⟨_, ⟨x, hx, s, hs, rfl⟩, t, ht, rfl⟩
          rw [hπ x (hZP hx)] at ht
          exact ⟨_, ⟨x, hx, t, ht, rfl⟩, s, hs, add_right_comm _ _ _⟩
      · ext z
        rw [hTPsp, hTEsp, ← hsweep]
        constructor
        · rintro (⟨x, hx, s, hs, rfl⟩ | ⟨_, ⟨x, hx, t, ht, rfl⟩, rfl⟩ |
            ⟨_, ⟨x, hx, t, ht, rfl⟩, rfl⟩)
          · exact ⟨_, ⟨x, hx, s, hs, rfl⟩, 0, ⟨le_rfl, by rw [hπ x (hZP hx)]; exact hℓ x hx⟩,
              Or.inl rfl, by simp⟩
          · exact ⟨_, ⟨x, hx, a, left_mem_Icc.2 hab, rfl⟩, t, by rwa [hπ x (hZP hx)],
              Or.inr (Or.inl ⟨x, hx, rfl⟩), add_right_comm _ _ _⟩
          · exact ⟨_, ⟨x, hx, b, right_mem_Icc.2 hab, rfl⟩, t, by rwa [hπ x (hZP hx)],
              Or.inr (Or.inr ⟨x, hx, rfl⟩), add_right_comm _ _ _⟩
        · rintro ⟨_, ⟨x, hx, s, hs, rfl⟩, t, ht, hcase, rfl⟩
          rw [hπ x (hZP hx)] at ht
          rcases hcase with rfl | ⟨x', hx', e⟩ | ⟨x', hx', e⟩
          · exact Or.inl ⟨x, hx, s, hs, by simp⟩
          · obtain ⟨rfl, rfl⟩ := huniq x' (hZP hx') x (hZP hx) _ _ e
            exact Or.inr (Or.inl ⟨_, ⟨x', hx', t, ht, rfl⟩, (add_right_comm _ _ _)⟩)
          · obtain ⟨rfl, rfl⟩ := huniq x' (hZP hx') x (hZP hx) _ _ e
            exact Or.inr (Or.inr ⟨_, ⟨x', hx', t, ht, rfl⟩, (add_right_comm _ _ _)⟩)
    obtain ⟨T₁, hT₁, hT₁sp⟩ := exists_prism_triangulation S₁ hS₁ d hab
      fun x hx x' hx' => htrd x (hS₁P hx) x' (hS₁P hx')
    have h2 := polyhedronCollapses_union h1 T₁ hT₁ fun z ⟨hz, hz'⟩ => by
      rw [hT₁sp] at hz'
      obtain ⟨x, hx, s, hs, rfl⟩ := hz
      obtain ⟨x', hx', s', -, e⟩ := hz'
      obtain ⟨rfl, rfl⟩ := huniq x (hσP hx) x' (hS₁P hx') s s' e
      exact Or.inl ⟨x, ⟨hx', hx⟩, s, hs, rfl⟩
    obtain ⟨Tσ, hTσ, hTσsp, -⟩ := exists_simplexComplex (S.indep hσ) (S.nonempty_of_mem_faces hσ)
    obtain ⟨Ua, hUa, hUasp⟩ := exists_translate_triangulation Tσ hTσ (a • d)
    obtain ⟨Ub, hUb, hUbsp⟩ := exists_translate_triangulation Tσ hTσ (b • d)
    obtain ⟨U, hU, hUsp⟩ := exists_union_triangulation hUa hUb
    rw [hUasp, hUbsp, hTσsp] at hUsp
    have h3 := polyhedronCollapses_union hih U hU fun z ⟨hz, hz'⟩ => by
      rw [hUsp] at hz'
      obtain ⟨x, hx, s, -, rfl⟩ := hz
      rcases hz' with ⟨x', hx', e⟩ | ⟨x', hx', e⟩ <;>
        obtain ⟨rfl, rfl⟩ := huniq x' (hσP hx') x (hS₁P hx) _ _ e
      · exact Or.inl (Or.inl ⟨x', hx, rfl⟩)
      · exact Or.inl (Or.inr ⟨x', hx, rfl⟩)
    rw [hUsp] at h3
    rw [hT₁sp, ← prism_union, union_comm, ← hSsp, union_comm (prism Z d a b),
      union_assoc, union_eq_self_of_subset_left (prism_mono inter_subset_left d a b),
      union_comm] at h2
    convert polyhedronCollapses_trans h2 h3 using 1
    rw [hSsp, image_union, image_union]
    ac_rfl

end HandleCalculus
