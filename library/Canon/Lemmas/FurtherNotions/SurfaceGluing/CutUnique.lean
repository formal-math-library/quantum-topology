/-
A decorated surface that is cut along circles, once or twice, is determined by the circles.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.CutCobordism
import Canon.Lemmas.FurtherTheory.FRSGluing.CutUnique
import Canon.Lemmas.FurtherTheory.FRSGluing.TwiceCut
import Canon.Lemmas.FurtherNotions.SurfaceGluing.RoundCut
import Canon.Lemmas.SingularCohomology.Basic

/-!
# A cut surface is determined by the circles

Two decorated surfaces that are the same surface cut along the same circles are diffeomorphic
through the maps of their pieces, with their marked points and Lagrangian subspaces.

## Main results

* `FurtherNotions.SurfaceGluing.card_marks_of_isMarked`: the number of marked points.
* `FurtherNotions.SurfaceGluing.exists_diffeomorph_surfaceCut`: for surfaces that are cut once.
* `FurtherNotions.SurfaceGluing.exists_diffeomorph_twiceCut`: for surfaces that are cut twice.
-/

open AlgebraicTopology CategoryTheory MonoidalCategory BordismB DGGPR Manifold Set
open DefectTQFT.FRS (pole side)
open DefectTQFT.RoundSphere (S2 ofSpace)
open FurtherTheory.FRSGluing FurtherNotions.FRSGluing
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherNotions.SurfaceGluing

section Marks

variable {C : Type u} {E Γ Γ' : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier}
  {ε : ℝ} {t : Bool → Bool} {W : ι → Bool → C}

/-- Two marked points at one place are equal, up to the lengths of their framings. -/
theorem hasMark_unique {x : Γ.surface.carrier} {s s' : Bool} {v v' : EuclideanSpace ℝ (Fin 2)}
    {V V' : C} (h : HasMark Γ x s v V) (h' : HasMark Γ x s' v' V') :
    s = s' ∧ V = V' ∧ ∃ c > (0 : ℝ), v = c • v' := by
  obtain ⟨m, hm, h1, rfl, rfl, c, hc, hv⟩ := h
  obtain ⟨m', hm', h1', rfl, rfl, c', hc', hv'⟩ := h'
  obtain rfl := Γ.injOn_pt hm hm' (h1.trans h1'.symm)
  refine ⟨rfl, rfl, c⁻¹ * c', mul_pos (inv_pos.2 hc) hc', ?_⟩
  rw [mul_smul, ← hv', hv, inv_smul_smul₀ hc.ne']

/-- The length of the framing does not matter. -/
theorem hasMark_smul_iff {x : Γ.surface.carrier} {s : Bool} {v : EuclideanSpace ℝ (Fin 2)} {V : C}
    {c : ℝ} (hc : 0 < c) : HasMark Γ x s (c • v) V ↔ HasMark Γ x s v V := by
  constructor
  · rintro ⟨m, hm, h1, h2, h3, d, hd, hv⟩
    exact ⟨m, hm, h1, h2, h3, d * c, mul_pos hd hc, by rw [hv, mul_smul]⟩
  · rintro ⟨m, hm, h1, h2, h3, d, hd, hv⟩
    exact ⟨m, hm, h1, h2, h3, d * c⁻¹, mul_pos hd (inv_pos.2 hc), by
      rw [hv, smul_smul, inv_mul_cancel_right₀ hc.ne']⟩

/-- A map that matches the pieces keeps the marked points. -/
theorem hasMark_map {K : CutPieces (M := E.surface) f ε Γ.surface}
    {K' : CutPieces (M := E.surface) f ε Γ'.surface} (hK : K.IsMarked t W) (hK' : K'.IsMarked t W)
    {h : Γ.surface.carrier → Γ'.surface.carrier} (hh : MDifferentiable (𝓡 2) (𝓡 2) h)
    (hr : ∀ x ∉ equators f, h (K.rest x) = K'.rest x)
    (hc : ∀ i b, ∀ u ∈ polarCap ε b, h (K.cap i b u) = K'.cap i b u)
    {x : Γ.surface.carrier} {s : Bool} {v : EuclideanSpace ℝ (Fin 2)} {V : C}
    (hx : HasMark Γ x s v V) : HasMark Γ' (h x) s (mfderiv (𝓡 2) (𝓡 2) h x v) V := by
  have key : ∀ {y : Γ.surface.carrier} {y' : Γ'.surface.carrier} {s' w w' V'},
      HasMark Γ y s' w V' → HasMark Γ' y' s' w' V' → x = y → h y = y' →
        (mfderiv (𝓡 2) (𝓡 2) h y w : EuclideanSpace ℝ (Fin 2)) = w' →
          HasMark Γ' (h x) s (mfderiv (𝓡 2) (𝓡 2) h x v) V := by
    rintro y y' s' w w' V' h1 h2 rfl rfl rfl
    obtain ⟨rfl, rfl, c, hc, rfl⟩ := hasMark_unique hx h1
    exact HasMark.congr ((hasMark_smul_iff hc).2 h2) rfl (map_smul (mfderiv (𝓡 2) (𝓡 2) h x) c w)
  obtain ⟨m, hm, rfl, -⟩ := id hx
  rcases hK.only m hm with ⟨m', hm', e⟩ | ⟨i, b, e⟩
  · have hx' := hK.notMem m' hm'
    refine key (hK.old m' hm') (hK'.old m' hm') e (hr _ hx') ?_
    have he : h ∘ K.rest =ᶠ[𝓝 m'.pt] K'.rest :=
      (K.isClosed_equators.isOpen_compl.eventually_mem hx').mono hr
    have hd := mfderiv_comp m'.pt (hh (K.rest m'.pt)) (K.rest_oriented _ hx').mdifferentiableAt
    rw [he.mfderiv_eq] at hd
    exact (congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => A m'.vec)
      hd).symm
  · have hp := pole_mem_polarCap K.width.1 b
    refine key (hK.new i b) (hK'.new i b) e (hc i b _ hp) ?_
    exact (mfderiv_poleVec (hh _) (K.cap_oriented i b _ hp).mdifferentiableAt).trans
      (poleVec_congr (((CutPieces.isOpen_polarCap ε b).eventually_mem hp).mono (hc i b)))

/-- **The pieces and marked points of a cut surface are unique**, up to a diffeomorphism. -/
theorem exists_diffeomorph_pieces {K : CutPieces (M := E.surface) f ε Γ.surface}
    {K' : CutPieces (M := E.surface) f ε Γ'.surface} (hK : K.IsMarked t W)
    (hK' : K'.IsMarked t W) : ∃ h : Γ.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Γ'.surface.carrier,
      Γ.surface.orientation.Preserves Γ'.surface.orientation h ∧
      (∀ x ∉ equators f, h (K.rest x) = K'.rest x) ∧
      (∀ i b, ∀ u ∈ polarCap ε b, h (K.cap i b u) = K'.cap i b u) ∧
      ∀ x s v V, HasMark Γ' (h x) s (mfderiv (𝓡 2) (𝓡 2) h x v) V ↔ HasMark Γ x s v V := by
  obtain ⟨h, ho, hr, hc⟩ := K.exists_diffeomorph K'
  refine ⟨h, ho, hr, hc, fun x s v V => ⟨fun hx => ?_,
    hasMark_map hK hK' (h.mdifferentiable (by simp)) hr hc⟩⟩
  have h1 := hasMark_map hK' hK (h.symm.mdifferentiable (by simp))
    (fun x hx => h.symm_apply_eq.2 (hr x hx).symm)
    (fun i b u hu => h.symm_apply_eq.2 (hc i b u hu).symm) hx
  have hd := mfderiv_comp x (h.symm.mdifferentiable (by simp) (h x)) (h.mdifferentiable (by simp) x)
  rw [show h.symm ∘ h = id from funext h.symm_apply_apply, mfderiv_id] at hd
  exact HasMark.congr h1 (h.symm_apply_apply x).symm (congrArg
    (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => A v) hd)

/-- **A cut surface has two more marked points for each circle.** -/
theorem card_marks_of_isMarked {K : CutPieces (M := E.surface) f ε Γ.surface}
    (hK : K.IsMarked t W) : Nat.card Γ.marks = Nat.card E.marks + 2 * Nat.card ι := by
  have := E.finite_marks.to_subtype
  have := K.finite_index
  choose g hg hp using fun m : E.marks => hK.old m.1 m.2
  choose g' hg' hp' using fun p : ι × Bool => hK.new p.1 p.2
  have hpole := pole_mem_polarCap K.width.1
  have hne : ∀ m p, g m ≠ g' p := by
    rintro m ⟨i, b⟩ h
    have h1 := ((K.overlap _ (hK.notMem m.1 m.2) _ _ _ (hpole b)).1
      ((hp m).1.symm.trans ((congrArg MarkedPoint.pt h).trans (hp' (i, b)).1))).1
    rw [height_pole] at h1
    cases b <;> norm_num [side] at h1
  have he : Function.Bijective (Sum.elim (fun m => ⟨g m, hg m⟩) fun p => ⟨g' p, hg' p⟩ :
      E.marks ⊕ ι × Bool → Γ.marks) := by
    constructor
    · rintro (m | p) (m' | p') h <;> have h1 := congrArg Subtype.val h
      · rw [Subtype.ext (E.injOn_pt m.2 m'.2 (K.rest_injOn (hK.notMem _ m.2)
          (hK.notMem _ m'.2) ((hp m).1.symm.trans ((congrArg MarkedPoint.pt h1).trans
            (hp m').1))))]
      · exact absurd h1 (hne m p')
      · exact absurd h1.symm (hne m' p)
      · obtain ⟨h2, h3, -⟩ := K.cap_injective _ _ _ _ _ (hpole _) _ (hpole _)
          ((hp' p).1.symm.trans ((congrArg MarkedPoint.pt h1).trans (hp' p').1))
        rw [Prod.ext h2 h3]
    · rintro ⟨m, hm⟩
      rcases hK.only m hm with ⟨m', hm', h⟩ | ⟨i, b, h⟩
      · exact ⟨Sum.inl ⟨m', hm'⟩, Subtype.ext (Γ.injOn_pt (hg _) hm ((hp _).1.trans h.symm))⟩
      · exact ⟨Sum.inr (i, b), Subtype.ext (Γ.injOn_pt (hg' _) hm ((hp' _).1.trans h.symm))⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ he), Nat.card_sum, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]

/-- A diffeomorphism matches the Lagrangian subspaces if both ways they are pulled back into one
another. -/
theorem map_mem_lagrangian_iff (h : Γ.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Γ'.surface.carrier)
    (h1 : ∀ a ∈ Γ'.lagrangian, singularCohomologyB.map ℝ ℝ 1 ⟨h, h.continuous⟩ a ∈ Γ.lagrangian)
    (h2 : ∀ a ∈ Γ.lagrangian,
      singularCohomologyB.map ℝ ℝ 1 ⟨h.symm, h.symm.continuous⟩ a ∈ Γ'.lagrangian)
    (a : singularCohomologyB ℝ Γ'.surface.carrier ℝ 1) :
    singularCohomologyB.map ℝ ℝ 1 ⟨h, h.continuous⟩ a ∈ Γ.lagrangian ↔ a ∈ Γ'.lagrangian := by
  refine ⟨fun ha => ?_, h1 a⟩
  have e : (⟨h, h.continuous⟩ : C(_, _)).comp ⟨h.symm, h.symm.continuous⟩ = .id _ :=
    ContinuousMap.ext h.apply_symm_apply
  have h3 := h2 _ ha
  rwa [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, e, singularCohomologyB.map_id] at h3

end Marks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Lagrangian

variable {E E' Γ Γ' : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier}
  {f' : ι → S2 → E'.surface.carrier} {ε : ℝ} {U : ι → C} (K : SurfaceCut E f ε U Γ)
  (K' : SurfaceCut E' f' ε U Γ') {φ : C(E.surface.carrier, E'.surface.carrier)}
  (hf : ∀ i u, height u = 0 → φ (f i u) = f' i u) (hφ : ∀ x ∉ equators f, φ x ∉ equators f')
  {h : C(Γ.surface.carrier, Γ'.surface.carrier)}
  (hr : ∀ x ∉ equators f, h (K.rest x) = K'.rest (φ x))
  (hc : ∀ i b, ∀ u ∈ polarCap ε b, h (K.cap i b u) = K'.cap i b u)
include hf hφ hr hc

/-- Maps of the old and the cut surfaces that match the pieces extend over the cobordisms. -/
theorem exists_cobordism_map :
    ∃ g : C(K.cobordism.toBordismB.carrier, K'.cobordism.toBordismB.carrier),
      (∀ a, g (K.proj a) = K'.proj (a.1, h a.2)) ∧
      g.comp K.cobordism.toBordismB.inEnd = K'.cobordism.toBordismB.inEnd.comp h ∧
        g.comp K.cobordism.toBordismB.outEnd = K'.cobordism.toBordismB.outEnd.comp φ := by
  have hq := K.proj_continuous.isClosedMap.isQuotientMap K.proj_continuous K.proj_surjective
  let q : C(Icc (0 : ℝ) 1 × Γ.surface.carrier, K'.cobordism.toBordismB.carrier) :=
    ⟨fun a => K'.proj (a.1, h a.2), K'.proj_continuous.comp (by fun_prop)⟩
  have hfac : Function.FactorsThrough q (⟨K.proj, K.proj_continuous⟩ : C(_, _)) := fun a b hab => by
    rcases (K.proj_eq_iff a b).1 hab with rfl | ⟨ha, hb, i, u, hu, hab⟩
    · rfl
    · have h1 : u ∈ polarCap ε true := mem_polarCap_of_nonneg K.width.1 (by simpa [side] using hu)
      have h2 : mirror u ∈ polarCap ε false := mem_polarCap_of_nonneg K.width.1 (by
        rw [height_mirror]
        simpa [side] using hu)
      refine (K'.proj_eq_iff _ _).2 (Or.inr ⟨ha, hb, i, u, hu, ?_⟩)
      rcases hab with ⟨e, e'⟩ | ⟨e, e'⟩
      · exact Or.inl ⟨by rw [e, hc i true u h1], by rw [e', hc i false _ h2]⟩
      · exact Or.inr ⟨by rw [e, hc i true u h1], by rw [e', hc i false _ h2]⟩
  have hg : ∀ a, hq.lift q hfac (K.proj a) = K'.proj (a.1, h a.2) :=
    DFunLike.congr_fun (hq.lift_comp q hfac)
  refine ⟨hq.lift q hfac, hg, ContinuousMap.ext fun x => ?_, ContinuousMap.ext fun x => ?_⟩
  · have e {S : DecoratedSurface C} (x : S.surface.carrier) :
        cylinderInCollar S.surface.carrier (halfLineMk 0, x) = ((0 : unitInterval), x) := by
      refine Prod.ext (Subtype.ext ?_) rfl
      rw [cylinderInCollar_fst]
      simp [collarProfile]
    have h1 := K.proj_bottom (halfLineMk 0, x)
    have h2 := K'.proj_bottom (halfLineMk 0, h x)
    rw [e] at h1 h2
    exact (congrArg _ h1.symm).trans ((hg _).trans h2)
  · by_cases hx : x ∈ equators f
    · obtain ⟨i, u, hu, rfl⟩ := mem_equators_iff.1 hx
      have h1 : u ∈ polarCap ε true := mem_polarCap_of_nonneg K.width.1 (by rw [hu, mul_zero])
      exact (congrArg _ (K.proj_rim i true hu).symm).trans ((hg _).trans
        ((congrArg (fun y => K'.proj (_, y)) (hc i true u h1)).trans ((K'.proj_rim i true hu).trans
          (congrArg _ (hf i u hu).symm))))
    · exact (congrArg _ (K.proj_top x hx).symm).trans ((hg _).trans
        ((congrArg (fun y => K'.proj (_, y)) (hr x hx)).trans (K'.proj_top _ (hφ x hx))))

/-- If the old Lagrangian subspace is pulled back into the old one, so is the new one. -/
theorem map_mem_lagrangian
    (hL : ∀ a ∈ E'.lagrangian, singularCohomologyB.map ℝ ℝ 1 φ a ∈ E.lagrangian)
    {a : singularCohomologyB ℝ Γ'.surface.carrier ℝ 1} (ha : a ∈ Γ'.lagrangian) :
    singularCohomologyB.map ℝ ℝ 1 h a ∈ Γ.lagrangian := by
  obtain ⟨g, -, h1, h2⟩ := exists_cobordism_map K K' hf hφ hr hc
  rw [K'.lagrangian] at ha
  obtain ⟨w, hw, rfl⟩ := ha
  rw [K.lagrangian]
  refine ⟨singularCohomologyB.map ℝ ℝ 1 g w, ?_, ?_⟩
  · show singularCohomologyB.map ℝ ℝ 1 _ (singularCohomologyB.map ℝ ℝ 1 g w) ∈ E.lagrangian
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h2, singularCohomologyB.map_comp]
    exact hL _ hw
  · rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      ← singularCohomologyB.map_comp, h1]

end Lagrangian

section Once

variable {E Γ Γ' : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ}
  {U : ι → C}

/-- For cuts of one surface. -/
theorem map_mem_lagrangian_surfaceCut (K : SurfaceCut E f ε U Γ) (K' : SurfaceCut E f ε U Γ')
    {h : C(Γ.surface.carrier, Γ'.surface.carrier)} (hr : ∀ x ∉ equators f, h (K.rest x) = K'.rest x)
    (hc : ∀ i b, ∀ u ∈ polarCap ε b, h (K.cap i b u) = K'.cap i b u)
    {a : singularCohomologyB ℝ Γ'.surface.carrier ℝ 1} (ha : a ∈ Γ'.lagrangian) :
    singularCohomologyB.map ℝ ℝ 1 h a ∈ Γ.lagrangian :=
  map_mem_lagrangian K K' (φ := .id _) (fun _ _ _ => rfl) (fun _ h => h) hr hc (fun a ha => by
    rwa [singularCohomologyB.map_id]) ha

/-- **A decorated surface that is cut along circles is determined by the circles**, up to a
diffeomorphism that matches the pieces. -/
theorem exists_diffeomorph_surfaceCut (K : SurfaceCut E f ε U Γ) (K' : SurfaceCut E f ε U Γ') :
    ∃ h : Γ.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Γ'.surface.carrier,
      Γ.surface.orientation.Preserves Γ'.surface.orientation h ∧
      (∀ x ∉ equators f, h (K.rest x) = K'.rest x) ∧
      (∀ i b, ∀ u ∈ polarCap ε b, h (K.cap i b u) = K'.cap i b u) ∧
      (∀ x s v V, HasMark Γ' (h x) s (mfderiv (𝓡 2) (𝓡 2) h x v) V ↔ HasMark Γ x s v V) ∧
      ∀ a, singularCohomologyB.map ℝ ℝ 1 ⟨h, h.continuous⟩ a ∈ Γ.lagrangian ↔
        a ∈ Γ'.lagrangian := by
  obtain ⟨h, ho, hr, hc, hm⟩ := exists_diffeomorph_pieces (K := K.toPieces) (K' := K'.toPieces)
    K.isMarked K'.isMarked
  exact ⟨h, ho, hr, hc, hm, map_mem_lagrangian_iff h
    (fun a => map_mem_lagrangian_surfaceCut K K' hr hc)
    fun a => map_mem_lagrangian_surfaceCut K' K (fun x hx => h.symm_apply_eq.2 (hr x hx).symm)
      fun i b u hu => h.symm_apply_eq.2 (hc i b u hu).symm⟩

end Once

section Twice

theorem map_notMem_equators {X Y ι : Type} {f : ι → S2 → X} {f' : ι → S2 → Y} {φ : X → Y}
    (hφ : Function.Injective φ) (hf : ∀ i u, height u = 0 → φ (f i u) = f' i u) {x : X}
    (hx : x ∉ equators f) : φ x ∉ equators f' := fun h => by
  obtain ⟨i, u, hu, e⟩ := mem_equators_iff.1 h
  exact hx (mem_equators_iff.2 ⟨i, u, hu, hφ ((hf i u hu).trans e)⟩)

/-- The pieces of a cut surface, as a cut of a diffeomorphic surface along given circles. -/
def pullPieces {M M' N N' : ClosedOrientedManifold 2} {ι : Type} {f : ι → S2 → M.carrier}
    {f' : ι → S2 → M'.carrier} {ε : ℝ} (K : CutPieces f ε N) (K' : CutPieces f' ε N')
    (φ : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier) (hφ : M.orientation.Preserves M'.orientation φ)
    (hf : ∀ i u, |height u| < ε → φ (f i u) = f' i u) : CutPieces f ε N' :=
  have h0 : ∀ i u, height u = 0 → φ (f i u) = f' i u := fun i u hu => hf i u (by
    rw [hu, abs_zero]
    exact K.width.1)
  have hx (x) (h : x ∉ equators f) : φ x ∉ equators f' := map_notMem_equators φ.injective h0 h
  { finite_index := K.finite_index
    width := K.width
    collar_oriented := K.collar_oriented
    collar_injective := K.collar_injective
    rest := K'.rest ∘ φ
    cap := K'.cap
    rest_oriented := fun x h => (K'.rest_oriented _ (hx x h)).comp ⟨φ.contMDiff x, hφ x⟩
    rest_injOn := fun x h y h' e => φ.injective (K'.rest_injOn (hx x h) (hx y h') e)
    cap_oriented := K'.cap_oriented
    cap_injective := K'.cap_injective
    overlap := fun x h i b u hu => (K'.overlap _ (hx x h) i b u hu).trans <|
      and_congr_right fun h0 => by
        rw [← hf i u (abs_height_lt K.width.1 hu h0.le)]
        exact φ.injective.eq_iff
    cover := fun y => (K'.cover y).imp_left fun ⟨x, h, e⟩ => ⟨φ.symm x,
      map_notMem_equators φ.symm.injective (fun i u hu => φ.symm_apply_eq.2 (h0 i u hu).symm) h, by
        rw [Function.comp_apply, φ.apply_symm_apply, e]⟩ }

variable {E S S' H H' : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ}
  {U U' : ι → C}

/-- If a map between surfaces that are left after two cuts matches the pieces, the Lagrangian
subspace is pulled back into the Lagrangian subspace. -/
theorem map_mem_lagrangian_twiceCut (T : TwiceCut E f ε U U' S H) (T' : TwiceCut E f ε U U' S' H')
    {h : C(S.surface.carrier, S'.surface.carrier)} (hr : ∀ x ∉ equators f, h (T.rest x) = T'.rest x)
    (hc : ∀ i b, ∀ u ∈ polarCap ε b, h (T.cap i b u) = T'.cap i b u)
    {a : singularCohomologyB ℝ S'.surface.carrier ℝ 1} (ha : a ∈ S'.lagrangian) :
    singularCohomologyB.map ℝ ℝ 1 h a ∈ S.lagrangian := by
  obtain ⟨φ, ho, hφr, hφc, -, hφL⟩ := exists_diffeomorph_surfaceCut T.first T'.first
  have hf : ∀ i u, |height u| < ε → φ (T.first.cap i false (halfTurn u)) =
      T'.first.cap i false (halfTurn u) := fun i u hu =>
    hφc i false _ (halfTurn_mem_polarCap (b := true) (mem_polarCap_of_abs hu))
  obtain ⟨g, -, hgr, hgc⟩ := T.second.toPieces.exists_diffeomorph
    (pullPieces T.second.toPieces T'.second.toPieces φ ho hf)
  have hg : ∀ x, g (Sum.inl x) = Sum.inl (h x) := fun x => by
    rcases T.pieces.cover x with ⟨x, hx, rfl⟩ | ⟨i, b, u, hu, rfl⟩
    · rw [TwiceCut.pieces_rest, hr x hx, ← T.second_rest x hx, ← T'.second_rest x hx, ← hφr x hx]
      exact hgr _ (T.rest_notMem hx)
    · rw [TwiceCut.pieces_cap, hc i b u hu]
      cases b
      · rw [← T.second_lower i u hu, ← T'.second_lower i u hu]
        exact hgc i true _ (halfTurn_mem_polarCap hu)
      · rw [← T.second_upper i u hu, ← T'.second_upper i u hu, ← hφc i true u hu]
        exact hgr _ (T.upper_notMem hu)
  obtain ⟨X, hX, hX'⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq ℝ ℝ 1 a
    (0 : singularCohomologyB ℝ H'.surface.carrier ℝ 1)
  have h1 : X ∈ (S'.sum H').lagrangian :=
    ⟨show singularCohomologyB.map ℝ ℝ 1 ContinuousMap.sumInl X ∈ S'.lagrangian by rwa [hX],
      show singularCohomologyB.map ℝ ℝ 1 ContinuousMap.sumInr X ∈ H'.lagrangian by
        rw [hX']
        exact zero_mem _⟩
  have h0 : ∀ i u, height u = 0 → φ (T.first.cap i false (halfTurn u)) =
      T'.first.cap i false (halfTurn u) := fun i u hu => hf i u (by
    rw [hu, abs_zero]
    exact T.first.width.1)
  have h2 := (map_mem_lagrangian T.second T'.second (φ := ⟨φ, φ.continuous⟩)
    (h := ⟨g, g.continuous⟩) h0 (fun x hx => map_notMem_equators φ.injective h0 hx) hgr hgc
    (fun a ha => (hφL a).2 ha) h1).1
  let inl : C(S.surface.carrier, (S.sum H).surface.carrier) := ⟨Sum.inl, continuous_inl⟩
  let inl' : C(S'.surface.carrier, (S'.sum H').surface.carrier) := ⟨Sum.inl, continuous_inl⟩
  have h3 : (⟨g, g.continuous⟩ : C(_, _)).comp inl = inl'.comp h := ContinuousMap.ext hg
  have h4 (X) : singularCohomologyB.map ℝ ℝ 1 inl
      (singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩ X) =
        singularCohomologyB.map ℝ ℝ 1 h (singularCohomologyB.map ℝ ℝ 1 inl' X) := by
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, h3, singularCohomologyB.map_comp,
      LinearMap.comp_apply]
  exact mem_of_eq_of_mem ((congrArg (singularCohomologyB.map ℝ ℝ 1 h) hX.symm).trans (h4 X).symm)
    (show singularCohomologyB.map ℝ ℝ 1 _ _ ∈ S.lagrangian from h2)

/-- **What is left of a surface that is cut twice is determined by the circles**, up to a
diffeomorphism that matches the pieces. -/
theorem exists_diffeomorph_twiceCut (T : TwiceCut E f ε U U' S H) (T' : TwiceCut E f ε U U' S' H') :
    ∃ h : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier,
      S.surface.orientation.Preserves S'.surface.orientation h ∧
      (∀ x ∉ equators f, h (T.rest x) = T'.rest x) ∧
      (∀ i b, ∀ u ∈ polarCap ε b, h (T.cap i b u) = T'.cap i b u) ∧
      (∀ x s v V, HasMark S' (h x) s (mfderiv (𝓡 2) (𝓡 2) h x v) V ↔ HasMark S x s v V) ∧
      ∀ a, singularCohomologyB.map ℝ ℝ 1 ⟨h, h.continuous⟩ a ∈ S.lagrangian ↔
        a ∈ S'.lagrangian := by
  obtain ⟨h, ho, hr, hc, hm⟩ := exists_diffeomorph_pieces T.isMarked T'.isMarked
  exact ⟨h, ho, hr, hc, hm, map_mem_lagrangian_iff h
    (fun a => map_mem_lagrangian_twiceCut T T' hr hc)
    fun a => map_mem_lagrangian_twiceCut T' T (fun x hx => h.symm_apply_eq.2 (hr x hx).symm)
      fun i b u hu => h.symm_apply_eq.2 (hc i b u hu).symm⟩

end Twice

end FurtherNotions.SurfaceGluing

end
