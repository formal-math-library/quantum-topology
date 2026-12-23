import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Total

/-!
# Isomorphisms of constructible bundles are homeomorphisms of their total spaces

Smooth maps of the unzips of constructible bundles over the simplex are compatible with the link
maps if and only if the map of the total spaces that they give is continuous.  So the isomorphisms
of constructible bundles are the homeomorphisms of the total spaces over the simplex that lift to
smooth maps of the unzips.

## Main definitions

* `HigherFusion.WalledBundle.totalMap`: the map of the total spaces given by smooth maps of
  the unzips.

## Main results

* `HigherFusion.WalledBundle.continuous_totalMap_iff`
* `HigherFusion.WalledBundle.Chain.laws_iff_exists_homeomorph`
-/

open Set Filter Topology

noncomputable section

namespace HigherFusion.WalledBundle

open ParameterSpace (cube)
open Region (face lower)

variable {P : ParameterSpace} {q n : ℕ} {X Y : WalledBundle P n} {i j : Fin (n + 1)}

/-- The whole unzip lies over the face towards its own stratum. -/
theorem mem_overFace_self (x : (X.unzip j).space) : x ∈ X.overFace j j :=
  ⟨le_rfl, mem_overCube x.2, fun h => absurd h (lt_irrefl _)⟩

/-- Continuous maps of an unzip that agree over the stratum are equal. -/
theorem eq_of_stratum {Z : Type*} [TopologicalSpace Z] [T2Space Z] {f g : (X.unzip j).space → Z}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : (X.unzip j).space, (∀ k, x.1.2.2 k ∈ Ioc 0 1) → f x = g x)
    (x : (X.unzip j).space) : f x = g x :=
  congrFun (Continuous.ext_on (X.dense_overFace j j) (hf.comp' continuous_subtype_val)
    (hg.comp' continuous_subtype_val) fun x hx => h x.1 hx) ⟨x, mem_overFace_self x⟩

variable {h : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (X.unzip j).dim →
    Fin (Y.unzip j).dim → ℝ}
  (hf : ∀ j : Fin (n + 1), (X.unzip j).IsSmoothMap (Y.unzip j) id (overCube P j) (h j))

/-- The map of the unzips. -/
def unzipMap (j : Fin (n + 1)) (x : (X.unzip j).space) : (Y.unzip j).space :=
  ⟨(h j x, x.1.2), (hf j).mapsTo x x.2 (mem_overCube x.2)⟩

/-- The map of the total spaces given by smooth maps of the unzips. -/
def totalMap (z : X.TotalSpace) : Y.TotalSpace :=
  totalPoint (unzipMap hf z.1 ⟨z.2, z.2.2.1⟩) z.2.2.2

/-- Smooth maps of the unzips are continuous. -/
theorem continuous_unzipMap (j : Fin (n + 1)) : Continuous (unzipMap hf j) := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
  exact (hf j).continuousOn_map.comp_continuous continuous_subtype_val fun x =>
    ⟨x.2, mem_overCube x.2⟩

/-- Smooth maps of the unzips that are compatible with the link maps lift the map of the total
spaces. -/
theorem totalMap_toTotal (hl : ∀ (i j : Fin (n + 1)) (hij : i ≤ j), ∀ w ∈ (X.unzip j).space,
      w.2.2 ∈ face i j → Y.link i j hij (h j w, w.2) =
        h i (X.link i j hij w, w.2.1, lower hij w.2.2)) (x : (X.unzip j).space) :
    totalMap hf (toTotal x) = toTotal (unzipMap hf j x) := by
  obtain ⟨i, hi, hg⟩ := exists_toUnzip x
  rw [toTotal_eq hi hg, toTotal_eq (x := unzipMap hf j x) hi hg]
  exact congrArg (Sigma.mk i) (Subtype.ext (Prod.ext (hl i j hi.1 x x.2 hi.2).symm rfl))

/-- **Maps of the unzips are compatible with the link maps if and only if the map of the total
spaces is continuous.** -/
theorem continuous_totalMap_iff : Continuous (totalMap hf) ↔
    ∀ (i j : Fin (n + 1)) (hij : i ≤ j), ∀ w ∈ (X.unzip j).space, w.2.2 ∈ face i j →
      Y.link i j hij (h j w, w.2) = h i (X.link i j hij w, w.2.1, lower hij w.2.2) := by
  refine ⟨fun hc i j hij x hx hi => ?_, fun hl => continuous_totalSpace_iff.2 fun j => ?_⟩
  · have key : ∀ x : (X.unzip j).space, totalMap hf (toTotal x) = toTotal (unzipMap hf j x) :=
      eq_of_stratum (hc.comp' continuous_toTotal)
        (continuous_toTotal.comp' (continuous_unzipMap hf j)) fun x hx =>
          (congrArg (totalMap hf) (toTotal_eq_totalPoint hx)).trans
            (toTotal_eq_totalPoint (x := unzipMap hf j x) hx).symm
    refine congrFun (Continuous.ext_on (X.dense_overFace i j)
      (f := fun x => Y.link i j hij (unzipMap hf j x))
      (g := fun x => h i (X.toUnzip i j x)) ?_ ?_ fun x hx => ?_) ⟨⟨x, hx⟩, hij, hi⟩
    · exact (Y.isLinkMap i j hij).continuousOn_map.comp_continuous
        (continuous_subtype_val.comp' ((continuous_unzipMap hf j).comp'
          continuous_subtype_val)) fun x => ⟨(unzipMap hf j x).2, x.2.2⟩
    · refine (hf i).continuousOn_map.comp_continuous (Continuous.prodMk ?_ ?_)
        fun x => ⟨(X.toUnzip i j x).2, mem_overCube (X.toUnzip i j x).2⟩
      · exact (X.isLinkMap i j hij).continuousOn_map.comp_continuous
          (continuous_subtype_val.comp' continuous_subtype_val) fun x => ⟨x.1.2, x.2.2⟩
      · exact (by fun_prop : Continuous fun x : X.overFace i j => x.1.1.2.1).prodMk
          (continuous_pi fun k => (continuous_apply (k.castLE hij)).comp' (by fun_prop))
    · have e := ((congrArg (totalMap hf) (toTotal_eq x.2 hx)).symm.trans (key x)).trans
        (toTotal_eq (x := unzipMap hf j x) x.2 hx)
      exact congrArg (fun z => z.1.1) (eq_of_heq (Sigma.mk.inj e).2).symm
  · simp only [totalMap_toTotal hf hl]
    exact continuous_toTotal.comp' (continuous_unzipMap hf j)

variable {bundle : Fin (q + 1) → WalledBundle P n}
  {iso : ∀ (a b : Fin (q + 1)) (j : Fin (n + 1)),
    (P.prod (cube j)).Points ((bundle a).unzip j).dim → Fin ((bundle b).unzip j).dim → ℝ}

/-- **Isomorphisms of constructible bundles over the simplex are homeomorphisms of their total
spaces.**  Smooth maps between the unzips of some bundles satisfy the laws of a chain of
isomorphisms if and only if they are lifts of homeomorphisms of the total spaces over the parameters
and the simplex that compose. -/
theorem Chain.laws_iff_exists_homeomorph
    (hf : ∀ (a b : Fin (q + 1)) (j : Fin (n + 1)), ((bundle a).unzip j).IsSmoothMap
      ((bundle b).unzip j) id (overCube P j) (iso a b j)) :
    ((∀ a j, ∀ w ∈ ((bundle a).unzip j).space, iso a a j w = w.1) ∧
      (∀ a b c j, ∀ w ∈ ((bundle a).unzip j).space, iso b c j (iso a b j w, w.2) = iso a c j w) ∧
        ∀ a b (i j : Fin (n + 1)) (h : i ≤ j), ∀ w ∈ ((bundle a).unzip j).space, w.2.2 ∈ face i j →
          (bundle b).link i j h (iso a b j w, w.2) =
            iso a b i ((bundle a).link i j h w, w.2.1, lower h w.2.2)) ↔
      ∃ φ : ∀ a b, (bundle a).TotalSpace ≃ₜ (bundle b).TotalSpace,
        (∀ a z, φ a a z = z) ∧ (∀ a b c z, φ b c (φ a b z) = φ a c z) ∧
          ∀ a b z, φ a b z = totalMap (hf a b) z ∧ base (φ a b z) = base z := by
  constructor
  · rintro ⟨hr, ht, hl⟩
    have hid : ∀ a z, totalMap (hf a a) z = z := fun a z => congrArg (Sigma.mk z.1)
      (Subtype.ext (Prod.ext (hr a z.1 z.2 z.2.2.1) rfl))
    have hc : ∀ a b d z, totalMap (hf b d) (totalMap (hf a b) z) = totalMap (hf a d) z :=
      fun a b d z => congrArg (Sigma.mk z.1) (Subtype.ext (Prod.ext
        (ht a b d z.1 z.2 z.2.2.1) rfl))
    have hφ : ∀ a b, Continuous (totalMap (hf a b)) := fun a b =>
      (continuous_totalMap_iff (hf a b)).2 fun i j hij x hx hi => hl a b i j hij x hx hi
    exact ⟨fun a b => ⟨⟨totalMap (hf a b), totalMap (hf b a),
      fun z => (hc a b a z).trans (hid a z), fun z => (hc b a b z).trans (hid b z)⟩,
        hφ a b, hφ b a⟩, hid, hc, fun _ _ _ => ⟨rfl, rfl⟩⟩
  · rintro ⟨φ, hid, hc, hφ⟩
    have inj : ∀ {X : WalledBundle P n} {j} {x y : (X.unzip j).space} {hx hy},
        totalPoint x hx = totalPoint y hy → x.1.1 = y.1.1 := fun e =>
      congrArg (fun z => z.1.1) (eq_of_heq (Sigma.mk.inj e).2)
    have hcont : ∀ a b j, Continuous fun x : ((bundle a).unzip j).space =>
        (unzipMap (hf a b) j x).1.1 := fun a b j =>
      continuous_fst.comp' (continuous_subtype_val.comp' (continuous_unzipMap (hf a b) j))
    refine ⟨fun a j x hx => ?_, fun a b d j x hx => ?_, fun a b i j hij x hx hi => ?_⟩
    · refine eq_of_stratum (hcont a a j) (continuous_fst.comp' continuous_subtype_val)
        (fun x hx => ?_) ⟨x, hx⟩
      exact inj ((hφ a a (totalPoint x hx)).1.symm.trans (hid a _))
    · refine eq_of_stratum ((hcont b d j).comp' (continuous_unzipMap (hf a b) j))
        (hcont a d j) (fun x hx => ?_) ⟨x, hx⟩
      have e := hc a b d (totalPoint x hx)
      rw [(hφ a b _).1, (hφ b d _).1, (hφ a d _).1] at e
      exact inj e
    · exact (continuous_totalMap_iff (hf a b)).1 ((congrArg Continuous
        (funext fun z => (hφ a b z).1)).mp (φ a b).continuous) i j hij x hx hi

end HigherFusion.WalledBundle

end
