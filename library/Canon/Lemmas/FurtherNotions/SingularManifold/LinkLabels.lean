import Canon.Lemmas.FurtherNotions.SingularManifold.NearSets

/-!
# The labels of the links of a manifold with singularities

Every vector over the label of a point of a link, or of a stratum, is the value of a vector there.
The labels of the points of the links over a stratum are continuous, so in a compact manifold with
singularities the labels of the strata are in compact sets.

## Main results

* `StructuredSingularityDatum.HasLinkLabel.exists_value`: every vector over the label of a point of
  a link is a value there.
* `StratifiedFrames.exists_continuous_linkLabel`: the labels of the points of the links.
* `ConeMaps.IsSingularManifold.exists_tendsto_label`: the labels of a stratum are in a compact set.
-/

open Bundle HigherBord Set Topology Filter

open scoped ContDiff Manifold

namespace CobordismSingularities

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]

/-- At a point of a link every vector over its label is the value of a vector of the link. -/
theorem StructuredSingularityDatum.HasLinkLabel.exists_value {i : Fin k} {j : Fin ((i : ℕ) + 1)}
    {a : (X.bundle i.succ).Base} {e : ℕ → ℝ} {y : (X.bundle (linkCodim j)).Total}
    (h : X.HasLinkLabel i j a e y.proj) : ∃ (u : ℕ → ℝ) (b : ℝ) (v : (X.bundle i.succ).Fiber a),
      (((e, u), (b, (⟨a, v⟩ : (X.bundle i.succ).Total))), y) ∈ X.link i j := by
  obtain ⟨⟨a, B⟩, rfl⟩ := (X.bundle i.succ).exists_frame a
  obtain ⟨t, hh, ht⟩ := exists_mem_boxFamily_linkIntervals n i
  obtain ⟨z, hz, hz1, hz2⟩ :=
    (hasLabel_linkTuple_iff (α := ⟨a, B⟩) (ht (ExtSimplex.vertex 0)) hh).2 h
  obtain ⟨r, σ, -, hσ⟩ := (X.isLink i ⟨a, B⟩).1 j
  obtain ⟨F, -, hlin, hG⟩ := (hσ 0).2.2
  replace hG : X.toStructuredShape.frameCylinder i ⟨a, B⟩ j = _ := hG
  change z ∈ X.toStructuredShape.frameCylinder i ⟨a, B⟩ j at hz
  rw [hG] at hz
  obtain ⟨q, rfl⟩ := hz
  obtain ⟨b, L, hL⟩ := hlin q.1.1 q.2.1.1 q.2.2
  obtain ⟨y₁, w⟩ := y
  obtain rfl : b = y₁ := (congrArg (fun y => y.proj) (hL q rfl)).symm.trans hz2
  obtain rfl : q.1.1.toInf.1 = e := congrArg (fun p => p.1.1) hz1
  let q' : cornerBundle (σ 0).M (i - (j : ℕ)) :=
    ⟨(q.1.1, (L.symm w).1), ⟨q.2.1.1, (L.symm w).2⟩, q.2.2⟩
  obtain ⟨-, -, b', v, -, hl⟩ := hG.superset ⟨q', rfl⟩
  exact ⟨extendZero r (L.symm w).1.1, b', B.repr.symm v,
    (congrArg (fun y => (((q.1.1.toInf.1, extendZero r (L.symm w).1.1), (b', _)), y) ∈ X.link i j)
      ((hL q' rfl).trans (congrArg (TotalSpace.mk b) (L.apply_symm_apply w)))).mp hl⟩

/-- The radial coordinates of the points of a link are not negative. -/
theorem StructuredSingularityDatum.radialCoord_nonneg {i : Fin k} {j : Fin ((i : ℕ) + 1)}
    {a : (X.bundle i.succ).Base} {e : PointVector}
    (h : (a, e) ∈ X.toStructuredShape.linkVectors i j) {i' : Fin (i : ℕ)} (hj : (j : ℕ) ≤ i') :
    0 ≤ e.1 (radialCoord i i') := by
  obtain ⟨α, rfl⟩ := (X.bundle i.succ).exists_frame a
  obtain ⟨t, hh, ht⟩ := exists_mem_boxFamily_linkIntervals n i
  obtain ⟨b, hb⟩ := exists_hasLinkLabel h
  obtain ⟨z, hz, hz1, -⟩ := (hasLabel_linkTuple_iff (ht (ExtSimplex.vertex 0)) hh).2 hb
  have := (X.linkTuple i α).strataPoints_radial_nonneg j 0 hz (i := i') hj
  rwa [hz1] at this

namespace StratifiedFrames

variable (S : StratifiedFrames X M)

/-- A vector at a point is determined by its value. -/
theorem frame_injective {j : Fin (k + 1)} (x : S.Stratum j) :
    Function.Injective fun v : TangentSpace (𝓡 (n - (j : ℕ))) x => S.frame j ⟨x, v⟩ := by
  obtain ⟨a, e, he⟩ := S.frame_linear j x
  intro v w h
  exact e.injective (TotalSpace.mk_inj.1 ((he v).symm.trans (Eq.trans h (he w))))

/-- Every vector over the label of a point is a value there. -/
theorem exists_frame_eq {j : Fin (k + 1)} (x : S.Stratum j) (v : (X.bundle j).Fiber (S.label x)) :
    ∃ w : TangentSpace (𝓡 (n - (j : ℕ))) x, S.frame j ⟨x, w⟩ = ⟨S.label x, v⟩ := by
  obtain ⟨a, e, he⟩ := S.frame_linear j x
  obtain rfl : S.label x = a := congrArg (fun y => y.proj) (he 0)
  exact ⟨e.symm v, by rw [he, e.apply_symm_apply]⟩

/-- The points of the links over a stratum have continuous labels. -/
theorem exists_continuous_linkLabel (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) : ∃ g : S.linkPoints i j → (X.bundle (linkCodim j)).Base,
      Continuous g ∧ ∀ x, X.HasLinkLabel i j (S.label x.1.2) x.1.1 (g x) := by
  obtain ⟨F, hF, hFe⟩ := (X.isLinkBundle i).1 j
  have hm : ∀ x : S.linkPoints i j, ((x.1.1, 0), ((0 : ℝ), (⟨S.label x.1.2, 0⟩ :
      (X.bundle i.succ).Total))) ∈ Prod.fst '' X.link i j := by
    intro x
    obtain ⟨⟨⟨e, b, ⟨a, v⟩⟩, z⟩, hz, he⟩ := x.2
    obtain ⟨z', hz'⟩ := X.exists_link_value i j hz 0 0
    have h1 : a = S.label x.1.2 := congrArg Prod.fst he
    have h2 : e = (x.1.1, 0) := congrArg Prod.snd he
    subst h1 h2
    exact ⟨_, hz', rfl⟩
  refine ⟨fun x => (F ⟨_, hm x⟩).proj, ?_,
    fun x => ⟨_, hFe.superset ⟨⟨_, hm x⟩, rfl⟩, rfl, rfl, rfl⟩⟩
  refine (FiberBundle.continuous_proj _ _).comp (hF.comp (Continuous.subtype_mk ?_ _))
  exact ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const).prodMk
    (continuous_const.prodMk ((Bundle.Trivialization.continuous_zeroSection ℝ).comp
      ((S.continuous_label _).comp (continuous_snd.comp continuous_subtype_val))))

end StratifiedFrames

/-- On a cone every tangent vector is a value of the link. -/
theorem ConeMaps.IsSingularManifold.exists_mem_link {S : ConeMaps X M} (hS : S.IsSingularManifold)
    {i : Fin k} {j : Fin ((i : ℕ) + 1)} {x : S.linkPoints i j} (hx : x ∈ S.openLinkPoints i j)
    {r : ℝ} (h0 : 0 < r) (hr : r < S.width x.1.2) {y : S.Stratum (linkCodim j)}
    (hy : y.1 = S.cone i (r, .mk j x)) (w : TangentSpace (𝓡 (n - (linkCodim j : ℕ))) y) :
    ∃ (u : ℕ → ℝ) (b : ℝ) (v : TangentSpace (𝓡 (n - (i.succ : ℕ))) x.1.2),
      (((x.1.1, u), (b, S.frame i.succ ⟨x.1.2, v⟩)), S.frame (linkCodim j) ⟨y, w⟩) ∈
        X.link i j := by
  have hl := hS.hasLinkLabel (y := y) hx h0 hr hy
  rw [← S.proj_frame y w] at hl
  obtain ⟨u, b, v, hz⟩ := hl.exists_value
  obtain ⟨v, hv⟩ := S.exists_frame_eq x.1.2 v
  exact ⟨u, b, v, hv ▸ hz⟩

/-- In a compact manifold with singularities the labels of a stratum are in a compact set: those of
an ultrafilter on the stratum converge. -/
theorem ConeMaps.IsSingularManifold.exists_tendsto_label [CompactSpace M] {S : ConeMaps X M}
    (hS : S.IsSingularManifold) {j : Fin (k + 1)} (U : Ultrafilter (S.Stratum j)) :
    ∃ a, Tendsto (S.label (j := j)) U (𝓝 a) := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds (U.map Subtype.val) (by simp)
  have hj : j ≤ S.codim x := isClosed_iff_ultrafilter.1 (S.isClosed_le_codim j) x _ hx
    (Ultrafilter.mem_map.2 (univ_mem' fun y => y.2.ge))
  replace hx : Tendsto (Subtype.val : S.Stratum j → M) U (𝓝 x) := hx
  obtain hj | hj := hj.eq_or_lt
  · exact ⟨_, ((S.continuous_label j).tendsto ⟨x, hj.symm⟩).comp (tendsto_subtype_rng.2 hx)⟩
  obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 ((Fin.zero_le _).trans_lt hj).ne'
  have hji : (j : ℕ) < (i : ℕ) + 1 := Fin.lt_def.1 (hj.trans_eq hi.symm)
  have hn : ∀ᶠ y : S.Stratum j in U, (y : M) ∈ S.near i :=
    hx.eventually ((hS.isOpen_near i).mem_nhds (Or.inl hi.symm))
  obtain ⟨z, hz⟩ := (hn.mono fun y hy => hS.exists_cone (j := ⟨j, hji⟩) (y := y) hy).choice
  obtain ⟨r, hr⟩ := (hz.mono fun y hy => hy.2).choice
  have hlim := hS.tendsto_of_tendsto_cone (p := fun y => (r y, .mk ⟨j, hji⟩ (z y)))
    (hr.mono fun y hy => ⟨hy.1.le, hy.2.1⟩) (s := ⟨x, hi.symm⟩)
    (hx.congr' (hr.mono fun y hy => hy.2.2))
  obtain ⟨z₀, -, hz₀⟩ := S.exists_tendsto_linkPoints i ⟨j, hji⟩ (U.map z) (s := ⟨x, hi.symm⟩)
    hlim.snd_nhds
  obtain ⟨g, hg, hgl⟩ := S.exists_continuous_linkLabel i ⟨j, hji⟩
  refine ⟨g z₀, ((hg.tendsto z₀).comp (f := z) hz₀).congr' ?_⟩
  filter_upwards [hz, hr] with y hy hy'
  exact (hgl _).unique (hS.hasLinkLabel (y := y) hy.1 hy'.1 hy'.2.1 hy'.2.2)

end CobordismSingularities
