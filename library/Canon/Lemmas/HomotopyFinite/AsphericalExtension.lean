/-
Maps of grid complexes into aspherical spaces with prescribed path transport.
-/
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.EilenbergMacLane.Filling
import Canon.Lemmas.HomotopyFinite.GridComplex
import Mathlib.Analysis.Convex.Contractible

/-!
# Extending maps into aspherical spaces over grid complexes

Let `U` be a path transport on `X` with values in `G` which takes every value on the paths
between any two points and which separates homotopy classes of paths, so that it identifies the
fundamental groupoid of `X` with `G`, and let the homotopy groups of `X` in degrees at least two
vanish.  Given a path transport `τ` on a grid complex, a map on a subcomplex along which `U`
pulls back to a gauge transform of `τ` extends to the whole complex with the same property.

## Main results

* `HomotopyFinite.agreesOn_support_of_forall_cell`: the property is checked cell by cell.
* `HomotopyFinite.exists_extension`: the extension.
-/

open Set Topology
open scoped unitInterval

noncomputable section

universe u v w

namespace HomotopyFinite

section Segment

variable {ι : Type u}

/-- The straight path between two points of a set of grid space whose segment lies in the set. -/
def segmentPath {S : Set (ι → ℝ)} (a b : S) (h : segment ℝ (a : ι → ℝ) b ⊆ S) : Path a b where
  toFun t := ⟨(1 - (t : ℝ)) • (a : ι → ℝ) + (t : ℝ) • (b : ι → ℝ),
    h ⟨1 - t, t, sub_nonneg.2 t.2.2, t.2.1, by ring, rfl⟩⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

/-- The straight path runs in the segment. -/
theorem segmentPath_mem {S : Set (ι → ℝ)} (a b : S) (h : segment ℝ (a : ι → ℝ) b ⊆ S) (t : I) :
    (segmentPath a b h t : ι → ℝ) ∈ segment ℝ (a : ι → ℝ) b :=
  ⟨1 - t, t, sub_nonneg.2 t.2.2, t.2.1, by ring, rfl⟩

end Segment

variable {X : Type v} [TopologicalSpace X] {G : Type w} [Group G]

section Agrees

variable {E : Type u} [TopologicalSpace E] {S : Set E}

/-- Along the paths of `A`, the pull-back of `U` by `f` is the gauge transform of `τ` by `g`. -/
def AgreesOn (U : PathTransport X G) (τ : PathTransport S G) (f : E → X) (g : E → G)
    (A : Set E) : Prop :=
  ∀ ⦃a b : S⦄ (p : Path a b), (∀ t, (p t : E) ∈ A) →
    ∀ q : Path (f a) (f b), (∀ t, q t = f (p t)) →
      U.toFun q = (g a)⁻¹ * τ.toFun p * g b

variable {U : PathTransport X G} {τ : PathTransport S G} {f f' : E → X} {g g' : E → G}
  {A B : Set E}

/-- Agreement passes to smaller sets. -/
theorem AgreesOn.mono (h : AgreesOn U τ f g A) (hBA : B ⊆ A) : AgreesOn U τ f g B :=
  fun _ _ p hp => h p fun t => hBA (hp t)

/-- Agreement on `A` depends only on the values on `A`. -/
theorem AgreesOn.congr (h : AgreesOn U τ f g A) (hf : EqOn f' f A) (hg : EqOn g' g A) :
    AgreesOn U τ f' g' A := by
  intro a b p hp q hq
  have ha : (a : E) ∈ A := by simpa using hp 0
  have hb : (b : E) ∈ A := by simpa using hp 1
  have := h p hp (q.cast (hf ha).symm (hf hb).symm) fun t => (hq t).trans (hf (hp t))
  rw [PathTransport.map_cast] at this
  rw [this, hg ha, hg hb]

/-- The image of a path in a set on which `f` is continuous. -/
def imagePath (hf : ContinuousOn f A) {a b : S} (p : Path a b) (hp : ∀ t, (p t : E) ∈ A) :
    Path (f a) (f b) where
  toFun t := f (p t)
  continuous_toFun := hf.comp_continuous (continuous_subtype_val.comp p.continuous) hp
  source' := by simp
  target' := by simp

/-- The image path is the composite with `f`. -/
@[simp]
theorem imagePath_apply (hf : ContinuousOn f A) {a b : S} (p : Path a b)
    (hp : ∀ t, (p t : E) ∈ A) (t : I) : imagePath hf p hp t = f (p t) :=
  rfl

/-- Agreement on a set on which `f` is continuous, stated on the image paths. -/
theorem agreesOn_iff (hf : ContinuousOn f A) :
    AgreesOn U τ f g A ↔ ∀ ⦃a b : S⦄ (p : Path a b) (hp : ∀ t, (p t : E) ∈ A),
      U.toFun (imagePath hf p hp) = (g a)⁻¹ * τ.toFun p * g b :=
  ⟨fun h _ _ p hp => h p hp _ fun _ => rfl, fun h _ _ p hp q hq => by
    rw [← h p hp, U.toFun_congr q (imagePath hf p hp) hq]⟩

/-- Transports along paths of a simply connected set depend only on the end points. -/
theorem toFun_eq_of_simplyConnected (hA : A ⊆ S) [SimplyConnectedSpace A] (hf : ContinuousOn f A)
    {a b : S} (p p' : Path a b) (hp : ∀ t, (p t : E) ∈ A) (hp' : ∀ t, (p' t : E) ∈ A) :
    τ.toFun p = τ.toFun p' ∧
      U.toFun (imagePath hf p hp) = U.toFun (imagePath hf p' hp') := by
  let a' : A := ⟨a, by simpa using hp 0⟩
  let b' : A := ⟨b, by simpa using hp 1⟩
  let lift : ∀ r : Path a b, (∀ t, (r t : E) ∈ A) → Path a' b' := fun r hr =>
    { toFun := fun t => ⟨r t, hr t⟩
      continuous_toFun := (continuous_subtype_val.comp r.continuous).subtype_mk _
      source' := Subtype.ext (by simp [a'])
      target' := Subtype.ext (by simp [b']) }
  have h : (lift p hp).Homotopic (lift p' hp') := SimplyConnectedSpace.paths_homotopic _ _
  let i : C(A, S) := ⟨Set.inclusion hA, continuous_inclusion hA⟩
  let F : C(A, X) := ⟨_, hf.domRestrict⟩
  refine ⟨?_, ?_⟩
  · calc τ.toFun p = τ.toFun ((lift p hp).map i.continuous) :=
        τ.toFun_congr _ _ fun t => Subtype.ext rfl
      _ = τ.toFun ((lift p' hp').map i.continuous) := τ.map_homotopic (h.map i)
      _ = τ.toFun p' := τ.toFun_congr _ _ fun t => Subtype.ext rfl
  · calc U.toFun (imagePath hf p hp) = U.toFun ((lift p hp).map F.continuous) :=
        U.toFun_congr _ _ fun t => rfl
      _ = U.toFun ((lift p' hp').map F.continuous) := U.map_homotopic (h.map F)
      _ = U.toFun (imagePath hf p' hp') := U.toFun_congr _ _ fun t => rfl

/-- The image of a composite of paths has the product of the transports. -/
theorem toFun_imagePath_trans (hf : ContinuousOn f A) {a b c : S} (p : Path a b) (p' : Path b c)
    (hp : ∀ t, (p t : E) ∈ A) (hp' : ∀ t, (p' t : E) ∈ A) (h : ∀ t, ((p.trans p') t : E) ∈ A) :
    U.toFun (imagePath hf (p.trans p') h) =
      U.toFun (imagePath hf p hp) * U.toFun (imagePath hf p' hp') := by
  rw [← U.map_trans]
  refine U.toFun_congr _ _ fun t => ?_
  simp only [imagePath_apply, Path.trans_apply]
  split_ifs <;> simp

/-- A composite of paths of a set stays in the set. -/
theorem trans_mem {a b c : S} (p : Path a b) (p' : Path b c) (hp : ∀ t, (p t : E) ∈ A)
    (hp' : ∀ t, (p' t : E) ∈ A) (t : I) : ((p.trans p') t : E) ∈ A := by
  rw [Path.trans_apply]
  split_ifs
  exacts [hp _, hp' _]

/-- A simply connected set on which agreement holds along one path from a base point to every
point agrees on all paths. -/
theorem agreesOn_of_simplyConnected (hA : A ⊆ S) [SimplyConnectedSpace A]
    (hf : ContinuousOn f A) {x : S}
    (h : ∀ a : S, (a : E) ∈ A → ∃ (p : Path x a) (hp : ∀ t, (p t : E) ∈ A),
      U.toFun (imagePath hf p hp) = (g x)⁻¹ * τ.toFun p * g a) :
    AgreesOn U τ f g A := by
  rw [agreesOn_iff hf]
  intro a b p hp
  obtain ⟨pa, hpa, ha⟩ := h a (by simpa using hp 0)
  obtain ⟨pb, hpb, hb⟩ := h b (by simpa using hp 1)
  obtain ⟨h1, h2⟩ := toFun_eq_of_simplyConnected (U := U) (τ := τ) hA hf (pa.trans p) pb
    (trans_mem pa p hpa hp) hpb
  rw [toFun_imagePath_trans hf pa p hpa hp, ha, hb] at h2
  rw [τ.map_trans] at h1
  rw [← h1] at h2
  have h3 : U.toFun (imagePath hf p hp) =
      ((g x)⁻¹ * τ.toFun pa * g a)⁻¹ * ((g x)⁻¹ * (τ.toFun pa * τ.toFun p) * g b) := by
    rw [← h2, inv_mul_cancel_left]
  rw [h3]
  group

/-- On a simply connected set, a gauge on a subset on which agreement holds along a path from
the base point extends to a gauge for which agreement holds on the whole set. -/
theorem exists_gauge_agreesOn (hA : A ⊆ S) [SimplyConnectedSpace A] (hf : ContinuousOn f A)
    {x : S} (hx : (x : E) ∈ A)
    (h : ∀ a : S, (a : E) ∈ B → ∃ (p : Path x a) (hp : ∀ t, (p t : E) ∈ A),
      U.toFun (imagePath hf p hp) = (g x)⁻¹ * τ.toFun p * g a) :
    ∃ g' : E → G, AgreesOn U τ f g' A ∧ EqOn g' g (insert (x : E) (B ∪ Aᶜ)) := by
  classical
  have : PathConnectedSpace A := inferInstance
  have hpath : ∀ a : S, (a : E) ∈ A → ∃ p : Path x a, ∀ t, (p t : E) ∈ A := fun a ha => by
    let r : Path (⟨x, hx⟩ : A) ⟨a, ha⟩ := PathConnectedSpace.somePath _ _
    exact ⟨(r.map (continuous_inclusion hA)).cast (Subtype.ext rfl) (Subtype.ext rfl),
      fun t => (r t).2⟩
  choose r hr using hpath
  let g' : E → G := fun e =>
    if he : e ∈ A then
      (τ.toFun (r ⟨e, hA he⟩ he))⁻¹ * g x *
        U.toFun (imagePath hf (r ⟨e, hA he⟩ he) (hr _ he))
    else g e
  have key : ∀ a : S, (a : E) ∈ A → (a : E) ∈ insert (x : E) B → g' a = g a := by
    intro a ha hab
    obtain ⟨p, hp, hpe⟩ : ∃ (p : Path x a) (hp : ∀ t, (p t : E) ∈ A),
        U.toFun (imagePath hf p hp) = (g x)⁻¹ * τ.toFun p * g a := by
      rcases mem_insert_iff.1 hab with hax | hab
      · obtain rfl : a = x := Subtype.ext hax
        refine ⟨Path.refl a, fun _ => ha, ?_⟩
        rw [U.toFun_congr (imagePath hf (Path.refl a) fun _ => ha) (Path.refl _) fun t => rfl]
        simp
      · exact h a hab
    obtain ⟨h1, h2⟩ := toFun_eq_of_simplyConnected (U := U) (τ := τ) hA hf (r a ha) p (hr a ha) hp
    simp only [g', dif_pos ha]
    rw [h1, h2, hpe]
    group
  have hgx : g' x = g x := key x hx (mem_insert _ _)
  refine ⟨g', agreesOn_of_simplyConnected hA hf (x := x) fun a ha => ⟨r a ha, hr a ha, ?_⟩, ?_⟩
  · rw [hgx]
    simp only [g', dif_pos ha]
    group
  · intro e he
    by_cases heA : e ∈ A
    · refine key ⟨e, hA heA⟩ heA ?_
      rcases he with he | he | he
      exacts [Or.inl he, Or.inr he, absurd heA he]
    · simp [g', heA]

end Agrees

section Grid

variable {ι : Type u} [DecidableEq ι] {S : Set (ι → ℝ)} {U : PathTransport X G}
  {τ : PathTransport S G} {f : (ι → ℝ) → X} {g : (ι → ℝ) → G}

/-- A convex set of grid space is simply connected. -/
theorem simplyConnectedSpace_carrier (c : GridCell ι) : SimplyConnectedSpace c.carrier :=
  have := c.convex_carrier.contractibleSpace ⟨_, c.corner_mem_carrier⟩
  inferInstance

/-- **Agreement is local.**  A map that is continuous on the points of a set of cells agrees
there as soon as it agrees on every cell. -/
theorem agreesOn_support_of_forall_cell {K : Finset (GridCell ι)}
    (hS : support K ⊆ S) (hf : ContinuousOn f (support K))
    (h : ∀ c ∈ K, AgreesOn U τ f g c.carrier) : AgreesOn U τ f g (support K) := by
  classical
  -- on the union of the cells through a point every path agrees
  have hstar : ∀ x ∈ support K,
      AgreesOn U τ f g (support {c ∈ K | x ∈ c.carrier}) := fun x hx => by
    have hsub : support {c ∈ K | x ∈ c.carrier} ⊆ support K :=
      support_mono (Finset.filter_subset _ _)
    obtain ⟨c₀, hc₀, hxc₀⟩ := mem_support.1 hx
    have hxs : x ∈ support {c ∈ K | x ∈ c.carrier} :=
      mem_support.2 ⟨c₀, Finset.mem_filter.2 ⟨hc₀, hxc₀⟩, hxc₀⟩
    have hconv : StarConvex ℝ x (support {c ∈ K | x ∈ c.carrier}) := by
      intro y hy a b ha hb hab
      obtain ⟨c, hc, hyc⟩ := mem_support.1 hy
      exact carrier_subset_support hc (c.convex_carrier (Finset.mem_filter.1 hc).2 hyc ha hb hab)
    have := hconv.contractibleSpace ⟨x, hxs⟩
    refine agreesOn_of_simplyConnected (hsub.trans hS) (hf.mono hsub) (x := ⟨x, hS hx⟩)
      fun a ha => ?_
    obtain ⟨c, hc, hac⟩ := mem_support.1 ha
    have hxc := (Finset.mem_filter.1 hc).2
    have hseg : segment ℝ x a ⊆ c.carrier := c.convex_carrier.segment_subset hxc hac
    refine ⟨segmentPath _ _ (hseg.trans ((carrier_subset_support hc).trans (hsub.trans hS))),
      fun t => carrier_subset_support hc (hseg (segmentPath_mem ⟨x, hS hx⟩ a _ t)), ?_⟩
    exact h c (Finset.mem_filter.1 hc).1 _ (fun t => hseg (segmentPath_mem ⟨x, hS hx⟩ a _ t)) _ fun t => rfl
  rw [agreesOn_iff hf]
  intro a b p hp
  -- neighbourhoods meeting only the cells through their centre
  let O : (ι → ℝ) → Set (ι → ℝ) := fun x => (⋃ c ∈ {c ∈ K | x ∉ c.carrier}, c.carrier)ᶜ
  have hO : ∀ x, IsOpen (O x) := fun x =>
    ((Finset.finite_toSet _).isClosed_biUnion fun c _ => c.isClosed_carrier).isOpen_compl
  have hmemO : ∀ x, x ∈ O x := fun x hx => by
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
    exact (Finset.mem_filter.1 hc).2 hxc
  have hOK : ∀ x, O x ∩ support K ⊆ support {c ∈ K | x ∈ c.carrier} := by
    rintro x y ⟨hy, hyK⟩
    obtain ⟨c, hc, hyc⟩ := mem_support.1 hyK
    refine mem_support.2 ⟨c, Finset.mem_filter.2 ⟨hc, ?_⟩, hyc⟩
    by_contra hxc
    exact hy (mem_iUnion₂.2 ⟨c, Finset.mem_filter.2 ⟨hc, hxc⟩, hyc⟩)
  have hval : Continuous fun t => (p t : ι → ℝ) := continuous_subtype_val.comp p.continuous
  obtain ⟨t, ht0, htmono, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun s : I => (fun t => (p t : ι → ℝ)) ⁻¹' O (p s)) (fun s => (hO _).preimage hval)
    (fun s _ => mem_iUnion.2 ⟨s, hmemO _⟩)
  let q := imagePath hf p hp
  have key : ∀ m, U.toFun (q.subpath 0 (t m)) =
      (g a)⁻¹ * τ.toFun (p.subpath 0 (t m)) * g (p (t m)) := by
    intro m
    induction m with
    | zero =>
      rw [ht0, Path.subpath_self, Path.subpath_self, PathTransport.map_refl,
        PathTransport.map_refl, p.source]
      simp
    | succ m ih =>
      obtain ⟨s, hs⟩ := ht m
      have hmem : ∀ r, (p.subpath (t m) (t (m + 1)) r : ι → ℝ) ∈
          support {c ∈ K | (p s : ι → ℝ) ∈ c.carrier} := fun r => by
        have : p.subpath (t m) (t (m + 1)) r ∈ range (p.subpath (t m) (t (m + 1))) := ⟨r, rfl⟩
        rw [Path.range_subpath_of_le p _ _ (htmono (Nat.le_succ m))] at this
        obtain ⟨r', hr', e⟩ := this
        exact e ▸ hOK _ ⟨hs hr', hp r'⟩
      have h2 : U.toFun (q.subpath (t m) (t (m + 1))) =
          (g (p (t m)))⁻¹ * τ.toFun (p.subpath (t m) (t (m + 1))) * g (p (t (m + 1))) :=
        hstar _ (hp s) (p.subpath (t m) (t (m + 1))) hmem _ fun r => rfl
      rw [← U.map_subpath_mul q 0 (t m) (t (m + 1)), ← τ.map_subpath_mul p 0 (t m) (t (m + 1)),
        ih, h2]
      group
  have h1 := key n
  rw [hn n le_rfl, Path.subpath_zero_one, Path.subpath_zero_one, PathTransport.map_cast,
    PathTransport.map_cast, p.target] at h1
  exact h1

end Grid

section Filling

variable {U : PathTransport X G}

/-- A map of the boundary of the square whose four sides, in the two ways round, have transports
with the same product extends to the square. -/
theorem exists_extend_square
    (hinj : ∀ ⦃x y : X⦄ (γ γ' : Path x y), U.toFun γ = U.toFun γ' → γ.Homotopic γ')
    (F : C(Cube.boundary (Fin 2), X))
    (hF : ∀ (bot : Path (F ⟨![0, 0], 1, .inl rfl⟩) (F ⟨![1, 0], 1, .inl rfl⟩))
      (right : Path (F ⟨![1, 0], 1, .inl rfl⟩) (F ⟨![1, 1], 1, .inr rfl⟩))
      (left : Path (F ⟨![0, 0], 1, .inl rfl⟩) (F ⟨![0, 1], 1, .inr rfl⟩))
      (top : Path (F ⟨![0, 1], 1, .inr rfl⟩) (F ⟨![1, 1], 1, .inr rfl⟩)),
      (∀ u, bot u = F ⟨![u, 0], 1, .inl rfl⟩) → (∀ v, right v = F ⟨![1, v], 0, .inr rfl⟩) →
      (∀ v, left v = F ⟨![0, v], 0, .inl rfl⟩) → (∀ u, top u = F ⟨![u, 1], 1, .inr rfl⟩) →
      U.toFun (bot.trans right) = U.toFun (left.trans top)) :
    ∃ g : C(I^(Fin 2), X), ∀ y : Cube.boundary (Fin 2), g y = F y := by
  let bot : Path (F ⟨![0, 0], 1, .inl rfl⟩) (F ⟨![1, 0], 1, .inl rfl⟩) :=
    { toFun := fun u => F ⟨![u, 0], 1, .inl rfl⟩
      continuous_toFun := F.continuous.comp (by fun_prop)
      source' := rfl
      target' := rfl }
  let right : Path (F ⟨![1, 0], 1, .inl rfl⟩) (F ⟨![1, 1], 1, .inr rfl⟩) :=
    { toFun := fun v => F ⟨![1, v], 0, .inr rfl⟩
      continuous_toFun := F.continuous.comp (by fun_prop)
      source' := rfl
      target' := rfl }
  let left : Path (F ⟨![0, 0], 1, .inl rfl⟩) (F ⟨![0, 1], 1, .inr rfl⟩) :=
    { toFun := fun v => F ⟨![0, v], 0, .inl rfl⟩
      continuous_toFun := F.continuous.comp (by fun_prop)
      source' := rfl
      target' := rfl }
  let top : Path (F ⟨![0, 1], 1, .inr rfl⟩) (F ⟨![1, 1], 1, .inr rfl⟩) :=
    { toFun := fun u => F ⟨![u, 1], 1, .inr rfl⟩
      continuous_toFun := F.continuous.comp (by fun_prop)
      source' := rfl
      target' := rfl }
  obtain ⟨h, hb, ht, hl, hr⟩ := Path.Homotopic.exists_square
    (hinj _ _ (hF bot right left top (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl))
  refine ⟨⟨fun y => h (y 0, y 1), by fun_prop⟩, ?_⟩
  rintro ⟨y, i, hi⟩
  have hy : ∀ u v, y 0 = u → y 1 = v → y = ![u, v] := fun u v h₀ h₁ => by
    ext j
    fin_cases j <;> simp [h₀, h₁]
  fin_cases i <;> rcases hi with hi | hi
  · exact (congrArg (fun u => h (u, y 1)) hi).trans ((hl _).trans
      (congrArg F (Subtype.ext (hy _ _ hi rfl).symm)))
  · exact (congrArg (fun u => h (u, y 1)) hi).trans ((hr _).trans
      (congrArg F (Subtype.ext (hy _ _ hi rfl).symm)))
  · exact (congrArg (fun u => h (y 0, u)) hi).trans ((hb _).trans
      (congrArg F (Subtype.ext (hy _ _ rfl hi).symm)))
  · exact (congrArg (fun u => h (y 0, u)) hi).trans ((ht _).trans
      (congrArg F (Subtype.ext (hy _ _ rfl hi).symm)))

/-- In a space with trivial `k`-th homotopy groups, `k ≥ 1`, a map of the boundary of the cube of
dimension `k + 1` extends to the cube. -/
theorem exists_extend_cube {k : ℕ} (hk : 0 < k)
    (hπ : ∀ x : X, Subsingleton (HomotopyGroup (Fin k) X x))
    (F : C(Cube.boundary (Fin (k + 1)), X)) :
    ∃ g : C(I^(Fin (k + 1)), X), ∀ y : Cube.boundary (Fin (k + 1)), g y = F y := by
  let K : Set (Fin (k + 1) → ℝ) := Set.univ.pi fun _ => Icc 0 1
  have hint : interior K = Set.univ.pi fun _ => Ioo 0 1 := by
    rw [interior_pi_set finite_univ]
    simp only [interior_Icc]
  let e : (I^(Fin (k + 1))) ≃ₜ K := Continuous.homeoOfEquivCompactToT2
    (f := { toFun := fun y => ⟨fun i => y i, fun i _ => (y i).2⟩
            invFun := fun z i => ⟨z.1 i, z.2 i (mem_univ i)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl })
    (Continuous.subtype_mk (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)) _)
  refine ContinuousMap.exists_extend_of_convex_body hk (by simp) hπ
    (convex_pi fun _ _ => convex_Icc 0 1) (isCompact_univ_pi fun _ => isCompact_Icc) ?_ e _
    (fun y => ?_) F
  · rw [hint]
    exact univ_pi_nonempty_iff.2 fun _ => nonempty_Ioo.2 zero_lt_one
  · rw [(isCompact_univ_pi fun _ => isCompact_Icc).isClosed.frontier_eq, hint, mem_sdiff,
      and_iff_right (e y).2]
    change y ∈ Cube.boundary _ ↔ ¬ (e y : Fin (k + 1) → ℝ) ∈ _
    simp only [mem_univ_pi, mem_Ioo, not_forall, Cube.boundary, mem_ofPred_eq]
    refine exists_congr fun i => ?_
    change _ ↔ ¬ (0 < (y i : ℝ) ∧ (y i : ℝ) < 1)
    rw [not_and_or, not_lt, not_lt]
    constructor
    · rintro (h | h) <;> simp [h]
    · rintro (h | h)
      exacts [.inl (Subtype.ext (le_antisymm h (y i).2.1)),
        .inr (Subtype.ext (le_antisymm (y i).2.2 h))]

end Filling

section Extension

variable {ι : Type u} [DecidableEq ι] {S : Set (ι → ℝ)} {U : PathTransport X G}
  {τ : PathTransport S G}

/-- In a cell of dimension at least two every point of the boundary is joined to the corner by two
segments of the boundary. -/
theorem exists_boundary_segments (c : GridCell ι) (hd : 2 ≤ c.free.card) {y : ι → ℝ}
    (hy : y ∈ c.boundary) :
    ∃ z, segment ℝ (fun i => (c.corner i : ℝ)) z ⊆ c.boundary ∧ segment ℝ z y ⊆ c.boundary := by
  obtain ⟨hyc, i, hi, hyi⟩ := hy
  obtain ⟨j, hj, hji⟩ : ∃ j ∈ c.free, j ≠ i := Finset.exists_mem_ne (by omega) i
  let z : ι → ℝ := Function.update y j (c.corner j : ℝ)
  have hz : z ∈ c.carrier := GridCell.mem_carrier.2 fun k => by
    rcases eq_or_ne k j with rfl | hk
    · simp [z, Int.cast_le.2 (c.corner_le_top k)]
    · simpa [z, hk] using GridCell.mem_carrier.1 hyc k
  refine ⟨z, fun w hw => ⟨c.convex_carrier.segment_subset c.corner_mem_carrier hz hw, j, hj,
    Or.inl ?_⟩, fun w hw => ⟨c.convex_carrier.segment_subset hz hyc hw, i, hi, ?_⟩⟩
  · obtain ⟨a, b, -, -, hab, rfl⟩ := hw
    simp [z, ← add_mul, hab]
  · obtain ⟨a, b, -, -, hab, rfl⟩ := hw
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_of_ne hji.symm,
      ← add_mul, hab, one_mul]
    exact hyi

/-- A map of a cell given in the coordinates of a cube, glued to a map outside the cell. -/
theorem exists_extend_map (c : GridCell ι) {n : ℕ} (φ : C(I^(Fin n), ι → ℝ))
    (hφi : Function.Injective φ) (hφr : range φ = c.carrier) (f : (ι → ℝ) → X)
    (F : C(I^(Fin n), X)) (hF : ∀ t, φ t ∈ c.boundary → F t = f (φ t)) :
    ∃ f' : (ι → ℝ) → X, ContinuousOn f' c.carrier ∧ EqOn f' f (c.boundary ∪ c.carrierᶜ) ∧
      ∀ t, f' (φ t) = F t := by
  classical
  have hφc : ∀ t, φ t ∈ c.carrier := fun t => hφr ▸ mem_range_self t
  let h : (I^(Fin n)) ≃ₜ c.carrier := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun t => (⟨φ t, hφc t⟩ : c.carrier))
      ⟨fun a b e => hφi (congrArg Subtype.val e), fun y => by
        obtain ⟨t, ht⟩ : (y : ι → ℝ) ∈ range φ := by rw [hφr]; exact y.2
        exact ⟨t, Subtype.ext ht⟩⟩) (φ.continuous.subtype_mk _)
  have hh : ∀ t, (h t : ι → ℝ) = φ t := fun _ => rfl
  have hφh : ∀ y, φ (h.symm y) = (y : ι → ℝ) := fun y => by rw [← hh, h.apply_symm_apply]
  refine ⟨fun y => if hy : y ∈ c.carrier then F (h.symm ⟨y, hy⟩) else f y, ?_, fun y hy => ?_,
    fun t => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (F.continuous.comp h.symm.continuous).congr fun y => ?_
    simp only [Set.domRestrict_apply, dif_pos y.2, Function.comp_apply]
  · by_cases hyc : y ∈ c.carrier
    · simp only [dif_pos hyc]
      rw [hF _ (by rw [hφh]; exact hy.resolve_right fun h => h hyc), hφh]
    · simp [hyc]
  · simp only [dif_pos (hφc t)]
    exact congrArg F (h.symm_apply_apply t)

/-- The map of a cell of dimension at least two, given on the boundary, extends to the cell. -/
theorem exists_extend_map_of_two_le
    (hinj : ∀ ⦃x y : X⦄ (γ γ' : Path x y), U.toFun γ = U.toFun γ' → γ.Homotopic γ')
    (hπ : ∀ (x : X) (k : ℕ), 2 ≤ k → Subsingleton (HomotopyGroup (Fin k) X x))
    (c : GridCell ι) {n : ℕ} (hn : 2 ≤ n) (φ : C(I^(Fin n), ι → ℝ))
    (hφc : ∀ t, φ t ∈ c.carrier)
    (hφb : ∀ t, φ t ∈ c.boundary ↔ t ∈ Cube.boundary (Fin n)) (hcS : c.carrier ⊆ S)
    (f : (ι → ℝ) → X) (g : (ι → ℝ) → G) (hf : ContinuousOn f c.boundary)
    (hag : AgreesOn U τ f g c.boundary) :
    ∃ F : C(I^(Fin n), X), ∀ t, φ t ∈ c.boundary → F t = f (φ t) := by
  match n, hn with
  | 2, _ =>
    let F₀ : C(Cube.boundary (Fin 2), X) :=
      ⟨fun y => f (φ y), hf.comp_continuous (φ.continuous.comp continuous_subtype_val)
        fun y => (hφb _).2 y.2⟩
    obtain ⟨F, hF⟩ := exists_extend_square hinj F₀
      (fun bot right left top hb hr hl ht => by
        have := simplyConnectedSpace_carrier c
        let P : C(Cube.boundary (Fin 2), c.carrier) :=
          ⟨fun y => ⟨φ y, hφc _⟩, (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
        let i : C(c.carrier, S) := ⟨Set.inclusion hcS, continuous_inclusion hcS⟩
        let qb : Path (P ⟨![0, 0], 1, .inl rfl⟩) (P ⟨![1, 0], 1, .inl rfl⟩) :=
          ⟨⟨fun u => P ⟨![u, 0], 1, .inl rfl⟩, P.continuous.comp (by fun_prop)⟩, rfl, rfl⟩
        let qr : Path (P ⟨![1, 0], 1, .inl rfl⟩) (P ⟨![1, 1], 1, .inr rfl⟩) :=
          ⟨⟨fun u => P ⟨![1, u], 0, .inr rfl⟩, P.continuous.comp (by fun_prop)⟩, rfl, rfl⟩
        let ql : Path (P ⟨![0, 0], 1, .inl rfl⟩) (P ⟨![0, 1], 1, .inr rfl⟩) :=
          ⟨⟨fun u => P ⟨![0, u], 0, .inl rfl⟩, P.continuous.comp (by fun_prop)⟩, rfl, rfl⟩
        let qt : Path (P ⟨![0, 1], 1, .inr rfl⟩) (P ⟨![1, 1], 1, .inr rfl⟩) :=
          ⟨⟨fun u => P ⟨![u, 1], 1, .inr rfl⟩, P.continuous.comp (by fun_prop)⟩, rfl, rfl⟩
        have m : ∀ y, ((i.comp P) y : ι → ℝ) ∈ c.boundary := fun y => (hφb _).2 y.2
        have eb := hag (qb.map i.continuous) (fun _ => m _) bot hb
        have er := hag (qr.map i.continuous) (fun _ => m _) right hr
        have el := hag (ql.map i.continuous) (fun _ => m _) left hl
        have et := hag (qt.map i.continuous) (fun _ => m _) top ht
        have key := τ.map_homotopic
          ((SimplyConnectedSpace.paths_homotopic (qb.trans qr) (ql.trans qt)).map i)
        rw [Path.map_trans, Path.map_trans, τ.map_trans, τ.map_trans] at key
        rw [U.map_trans, U.map_trans, eb, er, el, et]
        calc _ = (g (i (P ⟨![0, 0], 1, .inl rfl⟩)))⁻¹ *
              (τ.toFun (qb.map i.continuous) * τ.toFun (qr.map i.continuous)) *
              g (i (P ⟨![1, 1], 1, .inr rfl⟩)) := by group
          _ = (g (i (P ⟨![0, 0], 1, .inl rfl⟩)))⁻¹ *
              (τ.toFun (ql.map i.continuous) * τ.toFun (qt.map i.continuous)) *
              g (i (P ⟨![1, 1], 1, .inr rfl⟩)) := congrArg
                (fun z => (g (i (P ⟨![0, 0], 1, .inl rfl⟩)))⁻¹ * z *
                  g (i (P ⟨![1, 1], 1, .inr rfl⟩))) key
          _ = _ := by group)
    exact ⟨F, fun t ht => hF ⟨t, (hφb t).1 ht⟩⟩
  | m + 3, _ =>
    let F₀ : C(Cube.boundary (Fin (m + 3)), X) :=
      ⟨fun y => f (φ y), hf.comp_continuous (φ.continuous.comp continuous_subtype_val)
        fun y => (hφb _).2 y.2⟩
    obtain ⟨F, hF⟩ := exists_extend_cube (k := m + 2) (by omega) (fun x => hπ x _ (by omega)) F₀
    exact ⟨F, fun t ht => hF ⟨t, (hφb t).1 ht⟩⟩

/-- The filling of one cell whose boundary is given. -/
theorem exists_extend_cell
    (hsurj : ∀ (x y : X) (a : G), ∃ γ : Path x y, U.toFun γ = a)
    (hinj : ∀ ⦃x y : X⦄ (γ γ' : Path x y), U.toFun γ = U.toFun γ' → γ.Homotopic γ')
    (hπ : ∀ (x : X) (k : ℕ), 2 ≤ k → Subsingleton (HomotopyGroup (Fin k) X x)) [Nonempty X]
    (c : GridCell ι) (hcS : c.carrier ⊆ S) (f : (ι → ℝ) → X) (g : (ι → ℝ) → G)
    (hf : ContinuousOn f c.boundary) (hag : AgreesOn U τ f g c.boundary) :
    ∃ (f' : (ι → ℝ) → X) (g' : (ι → ℝ) → G), ContinuousOn f' c.carrier ∧
      AgreesOn U τ f' g' c.carrier ∧ EqOn f' f (c.boundary ∪ c.carrierᶜ) ∧
      EqOn g' g (c.boundary ∪ c.carrierᶜ) := by
  classical
  obtain ⟨φ, hφi, hφr, hφb⟩ := c.exists_param
  generalize hn : c.free.card = n at φ hφi hφr hφb
  have hφc : ∀ t, φ t ∈ c.carrier := fun t => hφr ▸ mem_range_self t
  have := simplyConnectedSpace_carrier c
  -- it is enough to give a filling and the agreement along paths from a base point
  suffices ∃ (f' : (ι → ℝ) → X) (x : S), ContinuousOn f' c.carrier ∧
      EqOn f' f (c.boundary ∪ c.carrierᶜ) ∧ (x : ι → ℝ) ∈ c.carrier ∧
      ∀ a : S, (a : ι → ℝ) ∈ c.boundary → ∃ (p : Path x a) (hp : ∀ t, (p t : ι → ℝ) ∈ c.carrier),
        ∀ q : Path (f' x) (f' a), (∀ t, q t = f' (p t)) →
          U.toFun q = (g x)⁻¹ * τ.toFun p * g a by
    obtain ⟨f', x, hf', hff, hx, h⟩ := this
    obtain ⟨g', hg', hgg⟩ := exists_gauge_agreesOn (U := U) (τ := τ) (g := g) hcS hf' hx fun a ha => by
        obtain ⟨p, hp, hq⟩ := h a ha
        exact ⟨p, hp, hq _ fun _ => rfl⟩
    exact ⟨f', g', hf', hg', hff, hgg.mono fun y hy => Or.inr hy⟩
  match n, hn with
  | 0, _ =>
    obtain ⟨f', hf', hff, -⟩ := exists_extend_map c φ hφi hφr f
      (ContinuousMap.const _ (Classical.arbitrary X)) fun t ht => by
        obtain ⟨i, -⟩ := (hφb t).1 ht
        exact i.elim0
    refine ⟨f', ⟨φ 0, hcS (hφc _)⟩, hf', hff, hφc _, fun a ha => ?_⟩
    obtain ⟨t, ht⟩ : (a : ι → ℝ) ∈ range φ := by rw [hφr]; exact c.boundary_subset ha
    obtain ⟨i, -⟩ := (hφb t).1 (ht ▸ ha)
    exact i.elim0
  | 1, _ =>
    have hec : Continuous fun (s : I) (_ : Fin 1) => s := by fun_prop
    have hb : ∀ t, φ t ∈ c.boundary ↔ t = (fun _ => 0) ∨ t = fun _ => 1 := fun t => by
      rw [hφb]
      constructor
      · rintro ⟨i, hi | hi⟩
        · exact Or.inl (funext fun j => Subsingleton.elim i j ▸ hi)
        · exact Or.inr (funext fun j => Subsingleton.elim i j ▸ hi)
      · rintro (rfl | rfl)
        exacts [⟨0, .inl rfl⟩, ⟨0, .inr rfl⟩]
    let p₀ : Path (⟨φ fun _ => 0, hcS (hφc _)⟩ : S) ⟨φ fun _ => 1, hcS (hφc _)⟩ :=
      { toFun := fun s => ⟨φ fun _ => s, hcS (hφc _)⟩
        continuous_toFun := (φ.continuous.comp hec).subtype_mk _
        source' := rfl
        target' := rfl }
    obtain ⟨γ, hγ⟩ := hsurj (f (φ fun _ => 0)) (f (φ fun _ => 1))
      ((g (φ fun _ => 0))⁻¹ * τ.toFun p₀ * g (φ fun _ => 1))
    obtain ⟨f', hf', hff, hfF⟩ := exists_extend_map c φ hφi hφr f
      (γ.toContinuousMap.comp ⟨fun t => t 0, continuous_apply 0⟩) fun t ht => by
        rcases (hb t).1 ht with rfl | rfl
        exacts [γ.source, γ.target]
    refine ⟨f', ⟨φ fun _ => 0, hcS (hφc _)⟩, hf', hff, hφc _, fun a ha => ?_⟩
    obtain ⟨t, ht⟩ : (a : ι → ℝ) ∈ range φ := by rw [hφr]; exact c.boundary_subset ha
    obtain ⟨a, haS⟩ := a
    subst ht
    rcases (hb t).1 ha with rfl | rfl
    · refine ⟨Path.refl _, fun _ => hφc _, fun q hq => ?_⟩
      rw [U.toFun_congr q (Path.refl (f' (φ fun _ => 0))) hq]
      simp
    · refine ⟨p₀, fun _ => hφc _, fun q hq => ?_⟩
      rw [← hγ]
      exact U.toFun_congr _ _ fun s => (hq s).trans (hfF _)
  | m + 2, hn =>
    obtain ⟨F, hF⟩ := exists_extend_map_of_two_le hinj hπ c (by omega) φ hφc hφb hcS f g hf hag
    obtain ⟨f', hf', hff, -⟩ := exists_extend_map c φ hφi hφr f F hF
    refine ⟨f', ⟨_, hcS c.corner_mem_carrier⟩, hf', hff, c.corner_mem_carrier, fun a ha => ?_⟩
    have hagb : AgreesOn U τ f' g c.boundary :=
      hag.congr (hff.mono subset_union_left) fun _ _ => rfl
    obtain ⟨z, hz, hzy⟩ := exists_boundary_segments c (by omega) ha
    have hzS : z ∈ S := hcS (c.boundary_subset (hzy (left_mem_segment ℝ z _)))
    let p₁ : Path (⟨_, hcS c.corner_mem_carrier⟩ : S) ⟨z, hzS⟩ :=
      segmentPath _ _ (hz.trans (c.boundary_subset.trans hcS))
    let p₂ : Path (⟨z, hzS⟩ : S) a :=
      segmentPath _ _ (hzy.trans (c.boundary_subset.trans hcS))
    have m₁ : ∀ t, (p₁ t : ι → ℝ) ∈ c.boundary := fun t => hz (segmentPath_mem ⟨_, hcS c.corner_mem_carrier⟩ ⟨z, hzS⟩ _ t)
    have m₂ : ∀ t, (p₂ t : ι → ℝ) ∈ c.boundary := fun t => hzy (segmentPath_mem ⟨z, hzS⟩ a _ t)
    exact ⟨p₁.trans p₂, fun t => c.boundary_subset (trans_mem p₁ p₂ m₁ m₂ t),
      hagb _ (trans_mem p₁ p₂ m₁ m₂)⟩

/-- **Extension over a complex.**  Let `U` take every value on the paths between two points and
separate their homotopy classes, and let the homotopy groups of `X` in degrees at least two
vanish.  A map on a subcomplex that agrees there with a path transport on the complex extends to
a map that agrees with it on the whole complex. -/
theorem exists_extension
    (hsurj : ∀ (x y : X) (a : G), ∃ γ : Path x y, U.toFun γ = a)
    (hinj : ∀ ⦃x y : X⦄ (γ γ' : Path x y), U.toFun γ = U.toFun γ' → γ.Homotopic γ')
    (hπ : ∀ (x : X) (k : ℕ), 2 ≤ k → Subsingleton (HomotopyGroup (Fin k) X x)) [Nonempty X]
    {L K : Finset (GridCell ι)} (hL : IsComplex L) (hK : IsComplex K) (hLK : L ⊆ K)
    (hKS : support K ⊆ S) (f : (ι → ℝ) → X) (g : (ι → ℝ) → G)
    (hf : ContinuousOn f (support L)) (hag : AgreesOn U τ f g (support L)) :
    ∃ (f' : (ι → ℝ) → X) (g' : (ι → ℝ) → G), ContinuousOn f' (support K) ∧
      AgreesOn U τ f' g' (support K) ∧ EqOn f' f (support L) ∧ EqOn g' g (support L) := by
  classical
  refine induction_on_cells hL hK hLK (fun K' => ∃ (f' : (ι → ℝ) → X) (g' : (ι → ℝ) → G),
    ContinuousOn f' (support K') ∧ AgreesOn U τ f' g' (support K') ∧ EqOn f' f (support L) ∧
      EqOn g' g (support L)) ⟨f, g, hf, hag, fun _ _ => rfl, fun _ _ => rfl⟩ ?_
  rintro K' c hLK' hK' hins hc hcK' hsub hmeet ⟨f₁, g₁, hf₁, hag₁, hfL, hgL⟩
  have hcS : c.carrier ⊆ S := (carrier_subset_support hc).trans hKS
  have hbK : c.boundary ⊆ support K' := hmeet ▸ inter_subset_right
  obtain ⟨f₂, g₂, hf₂, hag₂, hff, hgg⟩ := exists_extend_cell hsurj hinj hπ c hcS f₁ g₁
    (hf₁.mono hbK) (hag₁.mono hbK)
  have hold : ∀ y ∈ support K', y ∈ c.boundary ∪ c.carrierᶜ := fun y hy => by
    by_cases hyc : y ∈ c.carrier
    · exact Or.inl (hmeet ▸ ⟨hyc, hy⟩)
    · exact Or.inr hyc
  have hfK : EqOn f₂ f₁ (support K') := fun y hy => hff (hold y hy)
  have hgK : EqOn g₂ g₁ (support K') := fun y hy => hgg (hold y hy)
  have hcont : ContinuousOn f₂ (support (insert c K')) := by
    rw [support_insert]
    exact hf₂.union_of_isClosed (hf₁.congr hfK) c.isClosed_carrier (isClosed_support K')
  refine ⟨f₂, g₂, hcont, ?_, fun y hy => ?_, fun y hy => ?_⟩
  · refine agreesOn_support_of_forall_cell ((support_mono hsub).trans hKS) hcont fun d hd => ?_
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact hag₂
    · exact (hag₁.congr hfK hgK).mono (carrier_subset_support hd)
  · exact (hfK (support_mono hLK' hy)).trans (hfL hy)
  · exact (hgK (support_mono hLK' hy)).trans (hgL hy)

end Extension

end HomotopyFinite
