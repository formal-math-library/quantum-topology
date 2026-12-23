import Canon.Lemmas.HigherFusion.Ribbon.Strata.Projection

/-!
# Isomorphisms of bundles over the simplex are homeomorphisms of their total spaces

Framed maps of the resolutions of bundles over the simplex are compatible with the link maps if and
only if the maps of the total spaces that they give are continuous.  So the isomorphisms of bundles
are the homeomorphisms of the total spaces over the simplex that are smooth on the resolutions, with
homotopies of the framings.

## Main definitions

* `HigherFusion.Region.SimplexBundle.totalMap`: the map of the total spaces given by framed maps of
  the resolutions.

## Main results

* `HigherFusion.Region.SimplexBundle.continuous_totalMap_iff`
* `HigherFusion.Region.BundleChain.exists_iff_homeomorph`
-/

open Set Filter Topology

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (cube)

variable {P : ParameterSpace} {q n : ℕ}

namespace SimplexBundle

variable {B C : SimplexBundle P n} {i j : Fin (n + 1)}

/-- The whole resolution lies over the face towards its own stratum. -/
theorem mem_overFace_self (x : B.U j) : x ∈ B.overFace j j :=
  ⟨le_rfl, (B.subset j x x.2).2, fun h => absurd h (lt_irrefl _)⟩

variable (B i j) in
/-- The points over a face that have their images over the stratum are dense. -/
theorem dense_overFace :
    Dense {x : B.overFace i j | ∀ k, (B.toResolution i j x).1.2.2 k ∈ Ioc 0 1} := by
  rintro ⟨⟨x, hx⟩, hij, hi⟩
  obtain ⟨O, hO, hU⟩ := (B.isFramedMap j j le_rfl).exists_isOpen
  let y : ℝ → (P.prod (cube j)).Space := fun ε =>
    (x.1, x.2.1, fun k => if (k : ℕ) < i then max (x.2.2 k) ε else x.2.2 k)
  have hy : Continuous y := by
    refine continuous_const.prodMk (continuous_const.prodMk (continuous_pi fun k => ?_))
    split_ifs
    exacts [continuous_const.max continuous_id, continuous_const]
  have h0 : Tendsto y (𝓝[>] 0) (𝓝 x) := by
    refine (hy.tendsto' 0 x (Prod.ext rfl (Prod.ext rfl (funext fun k => ?_)))).mono_left
      nhdsWithin_le_nhds
    simp only [y, max_eq_left (hi.1 k).1, ite_self]
  have hyO : ∀ᶠ ε in 𝓝[>] 0, y ε ∈ O :=
    h0 (hO.mem_nhds (hU.le ⟨hx, (mem_overFace_self ⟨x, hx⟩).2⟩).1)
  have hy1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  refine closure_subtype.2 (closure_subtype.2 (mem_closure_of_tendsto h0 ?_))
  filter_upwards [hyO, hy1] with ε h h'
  have hu : ∀ k, (y ε).2.2 k ∈ Icc 0 1 := fun k => by
    simp only [y]
    split_ifs
    exacts [⟨h'.1.le.trans (le_max_right _ _), max_le (hi.1 k).2 h'.2⟩, hi.1 k]
  have hyU := (hU.ge ⟨h, (B.subset j x hx).1, hu, fun h => absurd h (lt_irrefl _)⟩).1
  refine ⟨⟨y ε, hyU⟩, ⟨⟨⟨y ε, hyU⟩, hij, hu, fun h => (if_neg (lt_irrefl _)).trans (hi.2 h)⟩,
    fun k => ⟨?_, (hu _).2⟩, rfl⟩, rfl⟩
  exact (h'.1.trans_le (le_max_right _ _)).trans_eq (if_pos k.2).symm

/-- Continuous maps of a resolution that agree over the stratum are equal. -/
theorem eq_of_stratum {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : B.U j → Y}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : B.U j, (∀ k, x.1.2.2 k ∈ Ioc 0 1) → f x = g x) (x : B.U j) : f x = g x :=
  congrFun (Continuous.ext_on (B.dense_overFace j j) (hf.comp' continuous_subtype_val)
    (hg.comp' continuous_subtype_val) fun x hx => h x.1 hx) ⟨x, mem_overFace_self x⟩

variable {h : ∀ j : Fin (n + 1), (P.prod (cube j)).Space → Fin 3 → ℝ}
  {H : ∀ j : Fin (n + 1), (P.prod (cube j)).Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}
  (hf : ∀ j, IsFramedMap (resolved (B.fibre j) (B.U j)) (resolved (C.fibre j) (C.U j)) (B.U j)
    (h j) (H j))

/-- The map of the resolutions. -/
def resolutionMap (j : Fin (n + 1)) (x : B.U j) : C.U j :=
  ⟨(h j x, x.1.2), ((hf j).mapsTo x x.2).2⟩

/-- The map of the total spaces given by framed maps of the resolutions. -/
def totalMap (z : B.TotalSpace) : C.TotalSpace :=
  totalPoint (resolutionMap hf z.1 ⟨z.2, B.generic z.1 z.2 z.2.2.1 z.2.2.2⟩) z.2.2.2

/-- Framed maps of the resolutions are continuous. -/
theorem continuous_resolutionMap (j : Fin (n + 1)) : Continuous (resolutionMap hf j) :=
  ((continuousOn_iff_continuous_domRestrict.1 (Map.continuousOn_ψ ⟨_, _, _, hf j⟩)).prodMk
    (continuous_snd.comp' continuous_subtype_val)).subtype_mk _

/-- Framed maps of the resolutions that are compatible with the link maps lift the map of the total
spaces. -/
theorem totalMap_toTotal (hl : ∀ (i j : Fin (n + 1)) (hij : i ≤ j), ∀ x ∈ B.U j, x.2.2 ∈ face i j →
      C.link i j hij (h j x, x.2) = h i (toLower hij x (B.link i j hij x))) (x : B.U j) :
    totalMap hf (toTotal x) = toTotal (resolutionMap hf j x) := by
  obtain ⟨i, hi, hg⟩ := exists_toResolution x
  rw [toTotal_eq hi hg, toTotal_eq (x := resolutionMap hf j x) hi hg]
  exact congrArg (Sigma.mk i) (Subtype.ext (Prod.ext (hl i j hi.1 x x.2 hi.2).symm rfl))

/-- **Maps of the resolutions are compatible with the link maps if and only if the map of the total
spaces is continuous.** -/
theorem continuous_totalMap_iff [T2Space C.TotalSpace] : Continuous (totalMap hf) ↔
    ∀ (i j : Fin (n + 1)) (hij : i ≤ j), ∀ x ∈ B.U j, x.2.2 ∈ face i j →
      C.link i j hij (h j x, x.2) = h i (toLower hij x (B.link i j hij x)) := by
  refine ⟨fun hc i j hij x hx hi => ?_, fun hl => continuous_totalSpace_iff.2 fun j => ?_⟩
  · have key : ∀ x : B.U j, totalMap hf (toTotal x) = toTotal (resolutionMap hf j x) :=
      eq_of_stratum (hc.comp' continuous_toTotal)
        (continuous_toTotal.comp' (continuous_resolutionMap hf j)) fun x hx =>
          (congrArg (totalMap hf) (toTotal_eq_totalPoint hx)).trans
            (toTotal_eq_totalPoint (x := resolutionMap hf j x) hx).symm
    refine congrFun (Continuous.ext_on (B.dense_overFace i j)
      (f := fun x => C.link i j hij (resolutionMap hf j x))
      (g := fun x => h i (B.toResolution i j x)) ?_ ?_ fun x hx => ?_) ⟨⟨x, hx⟩, hij, hi⟩
    · exact (Map.continuousOn_ψ ⟨_, _, _, C.isFramedMap i j hij⟩).comp_continuous
        (continuous_subtype_val.comp' ((continuous_resolutionMap hf j).comp'
          continuous_subtype_val)) fun x => ⟨(resolutionMap hf j x).2, x.2.2⟩
    · refine (Map.continuousOn_ψ ⟨_, _, _, hf i⟩).comp_continuous (Continuous.prodMk ?_ ?_)
        fun x => (B.toResolution i j x).2
      · exact (Map.continuousOn_ψ ⟨_, _, _, B.isFramedMap i j hij⟩).comp_continuous
          (continuous_subtype_val.comp' continuous_subtype_val) fun x => ⟨x.1.2, x.2.2⟩
      · exact (by fun_prop : Continuous fun x : B.overFace i j => x.1.1.2.1).prodMk
          (continuous_pi fun k => (continuous_apply (k.castLE hij)).comp' (by fun_prop))
    · have e := ((congrArg (totalMap hf) (toTotal_eq x.2 hx)).symm.trans (key x)).trans
        (toTotal_eq (x := resolutionMap hf j x) x.2 hx)
      exact congrArg (fun z => z.1.1) (eq_of_heq (Sigma.mk.inj e).2).symm
  · simp only [totalMap_toTotal hf hl]
    exact continuous_toTotal.comp' (continuous_resolutionMap hf j)

end SimplexBundle

open SimplexBundle

variable {bundle : Fin (q + 1) → SimplexBundle P n}
  {iso : Fin (q + 1) → Fin (q + 1) → ∀ j : Fin (n + 1), (P.prod (cube j)).Space → Fin 3 → ℝ}
  {isoFrame : Fin (q + 1) → Fin (q + 1) → ∀ j : Fin (n + 1), (P.prod (cube j)).Space →
    unitInterval → Matrix (Fin 3) (Fin 3) ℝ}

/-- **Isomorphisms of bundles over the simplex are homeomorphisms of their total spaces.**  Framed
maps between the resolutions of some bundles whose homotopies of frames multiply are a chain of
isomorphisms if and only if they come from homeomorphisms of the total spaces over the parameters
and the simplex that compose. -/
theorem BundleChain.exists_iff_homeomorph [∀ a, T2Space (bundle a).TotalSpace]
    (hf : ∀ a b j, IsFramedMap (resolved ((bundle a).fibre j) ((bundle a).U j))
      (resolved ((bundle b).fibre j) ((bundle b).U j)) ((bundle a).U j) (iso a b j)
        (isoFrame a b j))
    (hr : ∀ a j, ∀ x ∈ (bundle a).U j, ∀ t, isoFrame a a j x t = 1)
    (ht : ∀ a b c j, ∀ x ∈ (bundle a).U j, ∀ t,
      isoFrame b c j (iso a b j x, x.2) t * isoFrame a b j x t = isoFrame a c j x t)
    (hl : ∀ a b (i j : Fin (n + 1)) (h : i ≤ j), ∀ x ∈ (bundle a).U j, x.2.2 ∈ face i j → ∀ t,
      (bundle b).frame i j h (iso a b j x, x.2) t * isoFrame a b j x t =
        isoFrame a b i (toLower h x ((bundle a).link i j h x)) t * (bundle a).frame i j h x t) :
    (∃ c : BundleChain P q n, c.bundle = bundle ∧ c.iso = iso ∧ c.isoFrame = isoFrame) ↔
      ∃ φ : ∀ a b, (bundle a).TotalSpace ≃ₜ (bundle b).TotalSpace,
        (∀ a z, φ a a z = z) ∧ (∀ a b c z, φ b c (φ a b z) = φ a c z) ∧
          ∀ a b z, φ a b z = totalMap (hf a b) z ∧ base (φ a b z) = base z := by
  constructor
  · rintro ⟨c, rfl, rfl, rfl⟩
    have hid : ∀ a z, totalMap (hf a a) z = z := fun a z => congrArg (Sigma.mk z.1)
      (Subtype.ext (Prod.ext (c.refl a z.1 z.2 ((c.bundle a).generic _ _ z.2.2.1 z.2.2.2)).1 rfl))
    have hc : ∀ a b d z, totalMap (hf b d) (totalMap (hf a b) z) = totalMap (hf a d) z :=
      fun a b d z => congrArg (Sigma.mk z.1) (Subtype.ext (Prod.ext
        (c.trans a b d z.1 z.2 ((c.bundle a).generic _ _ z.2.2.1 z.2.2.2)).1 rfl))
    have hφ : ∀ a b, Continuous (totalMap (hf a b)) := fun a b =>
      (continuous_totalMap_iff (hf a b)).2 fun i j hij x hx hi => (c.link a b i j hij x hx hi).1
    exact ⟨fun a b => ⟨⟨totalMap (hf a b), totalMap (hf b a),
      fun z => (hc a b a z).trans (hid a z), fun z => (hc b a b z).trans (hid b z)⟩,
        hφ a b, hφ b a⟩, hid, hc, fun _ _ _ => ⟨rfl, rfl⟩⟩
  · rintro ⟨φ, hid, hc, hφ⟩
    have inj : ∀ {B : SimplexBundle P n} {j} {x y : B.U j} {hx hy},
        totalPoint x hx = totalPoint y hy → x.1.1 = y.1.1 := fun e =>
      congrArg (fun z => z.1.1) (eq_of_heq (Sigma.mk.inj e).2)
    have hcont : ∀ a b j, Continuous fun x : (bundle a).U j => (resolutionMap (hf a b) j x).1.1 :=
      fun a b j => continuous_fst.comp' (continuous_subtype_val.comp'
        (continuous_resolutionMap (hf a b) j))
    refine ⟨⟨bundle, iso, isoFrame, hf, fun a j x hx => ⟨?_, hr a j x hx⟩,
      fun a b d j x hx => ⟨?_, ht a b d j x hx⟩, fun a b i j hij x hx hi => ⟨?_,
        hl a b i j hij x hx hi⟩⟩, rfl, rfl, rfl⟩
    · refine eq_of_stratum (hcont a a j) (continuous_fst.comp' continuous_subtype_val)
        (fun x hx => ?_) ⟨x, hx⟩
      exact inj ((hφ a a (totalPoint x hx)).1.symm.trans (hid a _))
    · refine eq_of_stratum ((hcont b d j).comp' (continuous_resolutionMap (hf a b) j))
        (hcont a d j) (fun x hx => ?_) ⟨x, hx⟩
      have e := hc a b d (totalPoint x hx)
      rw [(hφ a b _).1, (hφ b d _).1, (hφ a d _).1] at e
      exact inj e
    · exact (continuous_totalMap_iff (hf a b)).1 ((congrArg Continuous
        (funext fun z => (hφ a b z).1)).mp (φ a b).continuous) i j hij x hx hi

end HigherFusion.Region

end
