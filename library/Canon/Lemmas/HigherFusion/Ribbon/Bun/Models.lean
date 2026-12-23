import Canon.Lemmas.HigherFusion.Ribbon.Bun.Lifts
import Canon.Lemmas.HigherFusion.Ribbon.Bun.SmoothMaps
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Unzips

/-!
# The local models of a constructible bundle as charts

The points of a space over the simplex have the topology for which its smooth maps are continuous.
Isomorphic open parts of two spaces are the domain and the image of a chart.  So the local models of
a constructible bundle are charts with values in total spaces of resolved bundles.

## Main results

* `HigherFusion.SmoothSpace.Carrier`: the points of the space.
* `HigherFusion.SmoothSpace.IsLocallyResolved.exists_localModels`: the charts.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open WalledBundle (toTotal toPlaces)

variable {P : ParameterSpace} {n : ℕ}

namespace SmoothSpace

variable {X Y : SmoothSpace P n} {O O' : Set (P.Places n)} {f g : P.Places n → Place}

variable (X) in
/-- The points of the space, with the topology of its smooth structure. -/
@[ext]
structure Carrier where
  /-- The place. -/
  val : P.Places n
  mem : val ∈ X.space

instance : TopologicalSpace X.Carrier where
  IsOpen U := X.IsOpen (Carrier.val '' U)
  isOpen_univ j k c hc v _ _ := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact ⟨⟨_, X.mem_space j k c hc w hw⟩, trivial, rfl⟩
  isOpen_inter s t hs ht := by
    rw [image_inter fun _ _ => Carrier.ext]
    exact fun j k c hc v hv h => (hs j k c hc v hv h.1).and (ht j k c hc v hv h.2)
  isOpen_sUnion S hS := by
    rintro j k c hc v hv ⟨x, ⟨s, hs, hx⟩, h⟩
    refine (hS s hs j k c hc v hv ⟨x, hx, h⟩).mono ?_
    rintro w ⟨y, hy, hw⟩
    exact ⟨y, ⟨s, hs, hy⟩, hw⟩

/-- The open sets of the space are open. -/
theorem IsOpen.isOpen_carrier (hO : X.IsOpen O) : _root_.IsOpen {x : X.Carrier | x.1 ∈ O} := by
  rintro j k c hc v hv ⟨x, hx, h⟩
  filter_upwards [hO j k c hc v hv (h ▸ hx), self_mem_nhdsWithin] with w hw hw'
  exact ⟨⟨_, X.mem_space j k c hc w hw'⟩, hw, rfl⟩

/-- A smooth map of an open part is continuous there. -/
theorem IsSmoothMap.exists_continuousOn [Nonempty Y.Carrier] (hO : X.IsOpen O)
    (hf : (X.inter O).IsSmoothMap Y f) : ∃ F : X.Carrier → Y.Carrier,
      ContinuousOn F {x | x.1 ∈ O} ∧ ∀ x, x.1 ∈ O → (F x).1 = (x.1.1, f x.1) := by
  classical
  let F (x : X.Carrier) : Y.Carrier :=
    if h : x.1 ∈ O then ⟨_, hf.mapsTo x.1 ⟨x.2, h⟩⟩ else Classical.arbitrary _
  have hF (x : X.Carrier) (hx : x.1 ∈ O) : (F x).1 = (x.1.1, f x.1) :=
    congrArg Carrier.val (dif_pos hx)
  refine ⟨F, continuousOn_iff'.2 fun t ht =>
    ⟨_, (hf.isOpen_inter_preimage hO ht).isOpen_carrier, Set.ext fun x => ?_⟩, hF⟩
  refine ⟨fun h => ⟨⟨h.2, F x, h.1, hF x h.2⟩, h.2⟩, fun ⟨⟨h, y, hy, hxy⟩, _⟩ => ⟨?_, h⟩⟩
  obtain rfl : F x = y := Carrier.ext ((hF x h).trans hxy.symm)
  exact hy

/-- Smooth maps to an open part are smooth maps to the space. -/
theorem IsSmoothMap.of_inter (hf : X.IsSmoothMap (Y.inter O) f) : X.IsSmoothMap Y f where
  eq_default := hf.eq_default
  mapsTo x hx := (hf.mapsTo x hx).1
  mapsTo_wall x hx := (hf.mapsTo_wall x hx).1
  map_mem j k c hc := (hf.map_mem j k c hc).1

/-- **Isomorphic open parts of spaces are the domain and the image of a chart.** -/
theorem exists_chart (hO : X.IsOpen O) (hO' : Y.IsOpen O')
    (hf : (X.inter O).IsSmoothMap (Y.inter O') f) (hg : (Y.inter O').IsSmoothMap (X.inter O) g)
    (hgf : ∀ x ∈ (X.inter O).space, g (x.1, f x) = x.2)
    (hfg : ∀ y ∈ (Y.inter O').space, f (y.1, g y) = y.2) (hX : (X.inter O).space.Nonempty) :
    ∃ φ : OpenPartialHomeomorph X.Carrier Y.Carrier, φ.source = {x | x.1 ∈ O} ∧
      φ.target = {y | y.1 ∈ O'} ∧ (∀ x ∈ φ.source, (φ x).1 = (x.1.1, f x.1)) ∧
        ∀ y ∈ φ.target, (φ.symm y).1 = (y.1.1, g y.1) := by
  obtain ⟨x, hx⟩ := hX
  have : Nonempty X.Carrier := ⟨⟨x, hx.1⟩⟩
  have : Nonempty Y.Carrier := ⟨⟨_, (hf.mapsTo x hx).1⟩⟩
  obtain ⟨F, hF, hFf⟩ := hf.of_inter.exists_continuousOn hO
  obtain ⟨G, hG, hGg⟩ := hg.of_inter.exists_continuousOn hO'
  have h1 (x : X.Carrier) (hx : x.1 ∈ O) : (F x).1 ∈ O' := hFf x hx ▸ (hf.mapsTo _ ⟨x.2, hx⟩).2
  have h2 (y : Y.Carrier) (hy : y.1 ∈ O') : (G y).1 ∈ O := hGg y hy ▸ (hg.mapsTo _ ⟨y.2, hy⟩).2
  let φ : OpenPartialHomeomorph X.Carrier Y.Carrier :=
    { toFun := F
      invFun := G
      source := {x | x.1 ∈ O}
      target := {y | y.1 ∈ O'}
      map_source' := h1
      map_target' := h2
      left_inv' x hx := Carrier.ext (by rw [hGg _ (h1 x hx), hFf x hx, hgf _ ⟨x.2, hx⟩])
      right_inv' y hy := Carrier.ext (by rw [hFf _ (h2 y hy), hGg y hy, hfg _ ⟨y.2, hy⟩])
      open_source := hO.isOpen_carrier
      open_target := hO'.isOpen_carrier
      continuousOn_toFun := hF
      continuousOn_invFun := hG }
  exact ⟨φ, rfl, rfl, hFf, hGg⟩

end SmoothSpace

namespace WalledBundle

variable [FiniteDimensional ℝ P.Vec] (B : WalledBundle P n)

/-- The points of the total space of a resolved bundle are those of its places. -/
def carrierEquiv : B.smoothSpace.Carrier ≃ₜ B.TotalSpace :=
  (Equiv.toHomeomorph (Equiv.ofBijective (fun z => (⟨toPlaces z, z, rfl⟩ : B.smoothSpace.Carrier))
    ⟨fun _ _ h => toPlaces_injective (congrArg (fun x => x.val) h),
      fun ⟨_, z, h⟩ => ⟨z, SmoothSpace.Carrier.ext h⟩⟩) fun s => by
    refine Iff.trans ?_ isOpen_smoothSpace_iff.symm
    refine iff_of_eq (congrArg _ (Set.ext fun z => ⟨fun h => ⟨_, h, rfl⟩, ?_⟩))
    rintro ⟨x, hx, h⟩
    obtain rfl : x = ⟨toPlaces z, z, rfl⟩ := SmoothSpace.Carrier.ext h
    exact hx).symm

variable {B}

/-- The place of a point of the total space. -/
theorem toPlaces_carrierEquiv (x : B.smoothSpace.Carrier) : toPlaces (B.carrierEquiv x) = x.1 :=
  congrArg (fun x => x.val) (B.carrierEquiv.symm_apply_apply x)

/-- Near a point a smooth map of an open part of a total space lifts to a map of the unzips that is
smooth there. -/
theorem exists_isSmoothAlong_lift {B' : WalledBundle P n} {O : Set (P.Places n)}
    (hO : B.smoothSpace.IsOpen O) {f : P.Places n → Place}
    (hf : (B.smoothSpace.inter O).IsSmoothMap B'.smoothSpace f) {j : Fin (n + 1)}
    {y : (B.unzip j).space} (hy : toPlaces (toTotal y) ∈ O) :
    ∃ g : (B.unzip j).space → (B'.unzip j).space,
      (P.prod (cube j)).IsSmoothAlong (fun z => z.1.2) (fun z => z.1.1) (fun z => (g z).1.1) y ∧
        ∀ᶠ z in 𝓝 y, toPlaces (toTotal z) ∈ O ∧ (g z).1.2 = z.1.2 ∧
          toPlaces (toTotal (g z)) = ((toPlaces (toTotal z)).1, f (toPlaces (toTotal z))) := by
  classical
  obtain ⟨g, hg, h⟩ := exists_isSmoothOn_lift hO hf j
  let g' (z : (B.unzip j).space) : (B'.unzip j).space :=
    if hz : toPlaces (toTotal z) ∈ O then ⟨_, (h z hz).1⟩ else ⟨_, (h y hy).1⟩
  have hg' {z : (B.unzip j).space} (hz : toPlaces (toTotal z) ∈ O) : g' z = ⟨_, (h z hz).1⟩ :=
    dif_pos hz
  have hU : ∀ᶠ z : (B.unzip j).space in 𝓝 y, toPlaces (toTotal z) ∈ O :=
    ((isOpen_smoothSpace_iff.1 hO).preimage continuous_toTotal).mem_nhds hy
  obtain ⟨G, hG, hgG⟩ := hg y.1 ⟨y.2, hy⟩
  have ht : Tendsto Subtype.val (𝓝 y) (𝓝[{w | ∃ h : w ∈ (B.unzip j).space,
      toPlaces (toTotal ⟨w, h⟩) ∈ O}] y.1) :=
    tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.continuousAt, hU.mono fun z hz => ⟨z.2, hz⟩⟩
  refine ⟨g', ⟨G, hG, ?_⟩, hU.mono fun z hz => ⟨hz, ?_⟩⟩
  · filter_upwards [hU, ht.eventually hgG] with z hz hz'
    rw [hg' hz]
    exact hz'
  · rw [hg' hz]
    exact ⟨rfl, (h z hz).2.1⟩

end WalledBundle

namespace SmoothSpace

variable {X Y : SmoothSpace P n} {O O' : Set (P.Places n)} {f g : P.Places n → Place}

/-- **An open part that is isomorphic to one of a total space is the domain of a chart** with values
in the total space. -/
theorem exists_totalChart [FiniteDimensional ℝ P.Vec] {B : WalledBundle P n} (hO : X.IsOpen O)
    (hO' : B.smoothSpace.IsOpen O') (hf : (X.inter O).IsSmoothMap (B.smoothSpace.inter O') f)
    (hg : (B.smoothSpace.inter O').IsSmoothMap (X.inter O) g)
    (hgf : ∀ x ∈ (X.inter O).space, g (x.1, f x) = x.2)
    (hfg : ∀ y ∈ (B.smoothSpace.inter O').space, f (y.1, g y) = y.2)
    (hX : (X.inter O).space.Nonempty) :
    ∃ φ : OpenPartialHomeomorph X.Carrier B.TotalSpace, φ.source = {x | x.1 ∈ O} ∧
      φ.target = {z | toPlaces z ∈ O'} ∧ (∀ x, x.1 ∈ O → toPlaces (φ x) = (x.1.1, f x.1)) ∧
        ∀ z, toPlaces z ∈ O' → (φ.symm z).1 = ((toPlaces z).1, g (toPlaces z)) := by
  obtain ⟨φ, hs, ht, hφ, hφ'⟩ := exists_chart hO hO' hf hg hgf hfg hX
  have h (z : B.TotalSpace) : (B.carrierEquiv.symm z).1 = toPlaces z := by
    rw [← WalledBundle.toPlaces_carrierEquiv, Homeomorph.apply_symm_apply]
  refine ⟨φ.transHomeomorph B.carrierEquiv, hs, ?_, fun x hx => ?_, fun z hz => ?_⟩
  · ext z
    simp [ht, h]
  · exact (WalledBundle.toPlaces_carrierEquiv _).trans (hφ x (hs ▸ hx))
  · refine (hφ' (B.carrierEquiv.symm z) (ht ▸ ?_)).trans ?_
    · exact (congrArg (· ∈ O') (h z)).mpr hz
    · rw [h]

/-- The points of a separated space are separated. -/
theorem IsSeparated.t2Space (hX : X.IsSeparated) : T2Space X.Carrier where
  t2 x y hxy :=
    have ⟨_, _, hO, hO', hx, hy, hd⟩ := hX x.1 x.2 y.1 y.2 fun h => hxy (Carrier.ext h)
    ⟨_, _, hO.isOpen_carrier, hO'.isOpen_carrier, hx, hy, hd.preimage Carrier.val⟩

/-- The local models `L` are those of the space `X`: the smooth maps to `X` are those that lift,
near every point, to a smooth map to the unzip of a model. -/
structure HasModels (X : SmoothSpace P n) {ι : Type} (L : LocalModels P n X.Carrier ι) : Prop where
  proj_eq : ∀ x, L.proj x = x.1.1
  mem_walls_iff : ∀ x, x ∈ L.walls ↔ x.1 ∈ X.wall
  mem_smooth_iff : ∀ {j : Fin (n + 1)} {k : ℕ} {c : Plot P j k}, c ∈ X.smooth j k ↔
    ∀ v ∈ c.domain, ∃ a, ∃ F : (Fin k → ℝ) → Fin ((L.bundle a).unzip j).dim → ℝ,
      ∃ U ∈ 𝓝[c.domain] v, ContDiffOn ℝ ∞ F U ∧ ∀ w ∈ U,
        ∃ (h : (F w, (c.base w).1) ∈ ((L.bundle a).unzip j).space) (x : X.Carrier),
          x ∈ (L.chart a).source ∧ x.1 = c.point w ∧ toTotal ⟨_, h⟩ = L.chart a x

/-- **The local models of a constructible bundle are charts** with values in the total spaces of
resolved bundles. -/
theorem IsLocallyResolved.exists_localModels [FiniteDimensional ℝ P.Vec]
    (hX : X.IsLocallyResolved) :
    ∃ (ι : Type) (_ : Countable ι) (L : LocalModels P n X.Carrier ι), X.HasModels L := by
  obtain ⟨O, hcov, h⟩ := hX
  choose hO B _ O' hO' f g hf hg hgf hfg using h
  choose φ hs ht hφ hφ' using fun i : {i // (X.inter (O i)).space.Nonempty} =>
    exists_totalChart (hO i) (hO' i) (hf i) (hg i) (hgf i) (hfg i) i.2
  let L : LocalModels P n X.Carrier {i // (X.inter (O i)).space.Nonempty} :=
    { proj x := x.1.1
      walls := {x | x.1 ∈ X.wall}
      bundle i := B i
      chart := φ
      exists_mem_source x :=
        have ⟨i, hi⟩ := mem_iUnion.1 (hcov x.2)
        ⟨⟨i, x.1, x.2, hi⟩, (hs _).ge hi⟩
      base_chart i x hx := congrArg Prod.fst (hφ i x ((hs i).le hx))
      mem_walls i x hx := by
        have h1 := hφ i x ((hs i).le hx)
        have hx' : x.1 ∈ X.space ∩ O i := ⟨x.2, (hs i).le hx⟩
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have := ((hg i).mapsTo_wall _ ⟨⟨_, h, rfl⟩, h1 ▸ ((hf i).mapsTo _ hx').2⟩).1
          rwa [h1, hgf i _ hx'] at this
        · obtain ⟨⟨z, hz, h2⟩, -⟩ := (hf i).mapsTo_wall _ ⟨h, hx'.2⟩
          exact WalledBundle.toPlaces_injective (h2.trans h1.symm) ▸ hz
      exists_lift a b j y hy hy' := by
        have hyO : toPlaces (toTotal y) ∈ O' a := (ht a).le hy
        have hyO' : toPlaces (toTotal y) ∈ O' a ∩ {x | (x.1, g a x) ∈ O b} :=
          ⟨hyO, (congrArg (· ∈ O b) (hφ' a _ hyO)).mp ((hs b).le hy')⟩
        obtain ⟨l, hl, hl'⟩ := WalledBundle.exists_isSmoothAlong_lift
          ((hg a).of_inter.isOpen_inter_preimage (hO' a) (hO b))
          ((hg a).of_inter.comp_inter (hf b).of_inter) hyO'
        refine ⟨l, hl, hl'.mono fun z hz => ⟨hz.2.1, WalledBundle.toPlaces_injective ?_⟩⟩
        have h1 := hφ' a _ hz.1.1
        rw [hz.2.2, hφ b _ (h1 ▸ hz.1.2), h1]
        exact congrArg (Prod.mk _) (compOn_of_mem ⟨⟨_, rfl⟩, hz.1⟩) }
  refine ⟨_, inferInstance, L, fun _ => rfl, fun _ => Iff.rfl, fun {j k c} =>
    ⟨fun hc v hv => ?_, fun h => ?_⟩⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (X.mem_space j k c hc v hv))
    have hi' : (X.inter (O i)).space.Nonempty := ⟨_, X.mem_space j k c hc v hv, hi⟩
    have hV := hO i j k c hc v hv hi
    obtain ⟨F, U, hU, hF, h⟩ := ((hf i).map_mem j k _ ⟨restrict_mem_smooth hc
      (inter_subset_left (t := {w | c.point w ∈ O i})), fun w hw => hw.2⟩).1 v ⟨hv, hi⟩
    refine ⟨⟨i, hi'⟩, F, U ∩ (c.domain ∩ {w | c.point w ∈ O i}),
      inter_mem ((nhdsWithin_inter_of_mem' hV).ge hU) (inter_mem self_mem_nhdsWithin hV),
      hF.mono inter_subset_left, fun w hw => ?_⟩
    obtain ⟨h1, h2⟩ := h w hw.1
    let x : X.Carrier := ⟨_, X.mem_space j k c hc w hw.2.1⟩
    exact ⟨h1, x, (hs _).ge hw.2.2, rfl,
      WalledBundle.toPlaces_injective (h2.trans (hφ ⟨i, hi'⟩ x hw.2.2).symm)⟩
  · refine X.mem_smooth j k c fun v hv => ?_
    obtain ⟨i, F, U, hU, hF, h⟩ := h v hv
    have hx (w) (hw : w ∈ U) : c.point w ∈ (X.inter (O i)).space := by
      obtain ⟨-, x, hx, hxw, -⟩ := h w hw
      exact hxw ▸ ⟨x.2, (hs i).le hx⟩
    let d : Plot P j k := ⟨U ∩ c.domain, c.base, c.place, c.contDiffOn.mono inter_subset_right⟩
    have hd : d.map (f i) ∈ ((B i).smoothSpace.inter (O' i)).smooth j k := by
      refine ⟨fun w _ => ⟨F, _, self_mem_nhdsWithin, hF.mono inter_subset_left, fun w hw => ?_⟩,
        fun w hw => ((hf i).mapsTo _ (hx w hw.1)).2⟩
      obtain ⟨h1, x, hx, hxw, h2⟩ := h w hw.1
      refine ⟨h1, (congrArg toPlaces h2).trans ((hφ i x ((hs i).le hx)).trans ?_)⟩
      rw [hxw]
      rfl
    refine ⟨_, ((hg i).map_mem j k _ hd).1, ?_⟩
    filter_upwards [hU, self_mem_nhdsWithin] with w hw hw'
    exact ⟨⟨hw, hw'⟩, rfl, hgf i _ (hx w hw)⟩

end SmoothSpace

end HigherFusion

end
