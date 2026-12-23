import Canon.AlgebraicTopology.Spectrum.LEC
import Canon.AlgebraicTopology.Spectrum.Spectrification
import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Levels

/-!
# Spectra given by generators and relations

Many spectra on a universe are described by a universal property of the following shape. There is
a space `T` of parameters and a family of fibres `pts i`; each point `(t, i, x)` is to give a
point of `Y` at a level `level t i`, it is to depend continuously on `t` on Thom spaces over
compact sets of parameters, some fibre points are to go to the base point, and some points are to
be structure-map translates of others. This file constructs a prespectrum with exactly these maps
to spectra, so that its spectrification is the universal spectrum.

The twisted half-smash product and the operadic smash product have this shape.
-/

universe u

open CategoryTheory OnePoint Topology

noncomputable section

namespace FoundationalLemmas

open SphereLSpectrum (allLevels)

open CoordinateFree

/-- Generators and relations for a spectrum on the complete universe of `U'`: parameters `T`,
fibres `pts i` of levels `level t i`, points that go to the base point, and relations
`rel p q a`, read as `q = σ(p, a)`. -/
structure SpectrumGenerators (U' : Type u) [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] where
  /-- The space of parameters. -/
  T : Type u
  /-- The topology of the parameters. -/
  [top : TopologicalSpace T]
  /-- The parameters form a Hausdorff space. -/
  [t2 : T2Space T]
  /-- The indices of the fibres. -/
  ι : Type u
  /-- The level of a fibre at a parameter. -/
  level : T → ι → (IndexingSet.univ : IndexingSet U')
  /-- The fibres. -/
  pts : ι → Type u
  /-- The topology of a fibre. -/
  [ptsTop : ∀ i, TopologicalSpace (pts i)]
  /-- The fibre points that go to the base point. -/
  isBase : ∀ i, pts i → Prop
  /-- `rel p q a`: the point `q` is the structure-map translate of the point `p` by `a`. -/
  rel : (T × Σ i, pts i) → (T × Σ i, pts i) → U' → Prop
  /-- The levels of related points are nested. -/
  rel_le : ∀ {p q a}, rel p q a → (level p.1 p.2.1).1 ≤ (level q.1 q.2.1).1
  /-- The translation of a relation lies in the complement of the smaller level. -/
  rel_mem : ∀ {p q a}, rel p q a → a ∈ (level q.1 q.2.1).1 ⊓ (level p.1 p.2.1).1ᗮ

/-- The topology of the space of parameters. -/
instance SpectrumGenerators.instTopologicalSpaceParameters {U' : Type u} [NormedAddCommGroup U']
    [InnerProductSpace ℝ U'] (G : SpectrumGenerators U') : TopologicalSpace G.T :=
  G.top

/-- The space of parameters is Hausdorff. -/
instance SpectrumGenerators.instT2SpaceParameters {U' : Type u} [NormedAddCommGroup U']
    [InnerProductSpace ℝ U'] (G : SpectrumGenerators U') : T2Space G.T :=
  G.t2

/-- The topology of a fibre. -/
instance SpectrumGenerators.instTopologicalSpacePts {U' : Type u} [NormedAddCommGroup U']
    [InnerProductSpace ℝ U'] (G : SpectrumGenerators U') (i : G.ι) :
    TopologicalSpace (G.pts i) :=
  G.ptsTop i

namespace SpectrumGenerators

variable {U' : Type u} [NormedAddCommGroup U'] [InnerProductSpace ℝ U']
  (G : SpectrumGenerators U')

/-- The part of the Thom space over `K` away from infinity at the level `W`. -/
abbrev Thom (K : Set G.T) (i : G.ι) (W : allLevels U') : Type u :=
  {p : G.T × W.1 // p.1 ∈ K ∧ (p.2 : U') ∈ (G.level p.1 i).1ᗮ}

/-- The function on a Thom space that a family of values induces: the structure-map translate of
the value at the parameter, and the base point at infinity. -/
def thomValue {Y : Prespectrum.{u, u} (allLevels U')}
    (pt : ∀ t i, C(G.pts i, Y.space (G.level t i)))
    (K : Set G.T) (i : G.ι) (W : allLevels U') (hK : ∀ t ∈ K, (G.level t i).1 ≤ W.1)
    (q : OnePoint (G.Thom K i W) × G.pts i) : Y.space W :=
  q.1.elim (Y.base W) fun p => Y.structureMap (G.level p.1.1 i) W (hK _ p.2.1)
    (pt p.1.1 i q.2, OnePoint.some ⟨p.1.2, p.1.2.2, p.2.2⟩)

/-- A family of values of the generators in a prespectrum that satisfies the relations. -/
@[ext]
structure Hom (Y : Prespectrum.{u, u} (allLevels U')) where
  /-- The value of a generator. -/
  pt : ∀ t i, C(G.pts i, Y.space (G.level t i))
  /-- Base generators go to the base point. -/
  pt_base : ∀ t i x, G.isBase i x → pt t i x = Y.base _
  /-- Related generators have translated values. -/
  pt_rel : ∀ {p q a} (h : G.rel p q a), pt q.1 q.2.1 q.2.2 =
    Y.structureMap _ _ (G.rel_le h) (pt p.1 p.2.1 p.2.2, OnePoint.some ⟨a, G.rel_mem h⟩)
  /-- The values are continuous on Thom spaces over compact sets of parameters. -/
  continuous_thom : ∀ K : Set G.T, IsCompact K → ∀ i W (hK : ∀ t ∈ K, (G.level t i).1 ≤ W.1),
    Continuous (G.thomValue pt K i W hK)

/-- The compact sets of parameters whose levels at `i` are inside `W`. -/
abbrev Cell (W : allLevels U') : Type u :=
  Σ i, {K : Set G.T // IsCompact K ∧ ∀ t ∈ K, (G.level t i).1 ≤ W.1}

/-- The cells at the level `W`, with a base point added. -/
abbrev Pre (W : allLevels U') : Type u :=
  PUnit.{u + 1} ⊕ Σ c : G.Cell W, OnePoint (G.Thom c.2.1 c.1 W) × G.pts c.1

/-- A point of a cell away from infinity. -/
def point {W : allLevels U'} (c : G.Cell W) (z : G.Thom c.2.1 c.1 W) (x : G.pts c.1) : G.Pre W :=
  Sum.inr ⟨c, (OnePoint.some z, x)⟩

/-- The identifications of the cells at the level `W`. -/
inductive Rel (W : allLevels U') : G.Pre W → G.Pre W → Prop
  | infty (c : G.Cell W) (x : G.pts c.1) :
      Rel W (Sum.inr ⟨c, (OnePoint.infty, x)⟩) (Sum.inl PUnit.unit)
  | base (c : G.Cell W) (z : G.Thom c.2.1 c.1 W) (x : G.pts c.1) (hx : G.isBase c.1 x) :
      Rel W (G.point c z x) (Sum.inl PUnit.unit)
  | cell (c c' : G.Cell W) (z : G.Thom c.2.1 c.1 W) (z' : G.Thom c'.2.1 c'.1 W)
      (x : G.pts c.1) (x' : G.pts c'.1) (hi : c.1 = c'.1) (ht : z.1.1 = z'.1.1)
      (hw : z.1.2 = z'.1.2) (hx : x ≍ x') : Rel W (G.point c z x) (G.point c' z' x')
  | translate (c c' : G.Cell W) (z : G.Thom c.2.1 c.1 W) (z' : G.Thom c'.2.1 c'.1 W)
      (x : G.pts c.1) (x' : G.pts c'.1) (a : U')
      (h : G.rel (z'.1.1, ⟨c'.1, x'⟩) (z.1.1, ⟨c.1, x⟩) a)
      (hw : (z'.1.2 : U') = a + z.1.2) : Rel W (G.point c z x) (G.point c' z' x')

/-- A cell is a cell at every higher level. -/
def Cell.incl {W W' : allLevels U'} (h : W.1 ≤ W'.1) (c : G.Cell W) : G.Cell W' :=
  ⟨c.1, c.2.1, c.2.2.1, fun t ht => (c.2.2.2 t ht).trans h⟩

/-- A point of a Thom space, translated to a higher level. -/
def Thom.translate {W W' : allLevels U'} (h : W.1 ≤ W'.1) (c : G.Cell W) (z : G.Thom c.2.1 c.1 W)
    (b : ↥(W'.1 ⊓ W.1ᗮ)) : G.Thom c.2.1 c.1 W' :=
  ⟨(z.1.1, ⟨(z.1.2 : U') + b, add_mem (h z.1.2.2) b.2.1⟩), z.2.1,
    add_mem z.2.2 (Submodule.orthogonal_le (c.2.2.2 _ z.2.1) b.2.2)⟩

/-- The smash of one-point compactifications to that of the product is continuous. -/
theorem continuous_onePointSmash {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]
    [T2Space P] [T2Space B] :
    Continuous fun q : OnePoint P × OnePoint B =>
      q.1.elim (∞ : OnePoint (P × B)) fun p => q.2.elim ∞ fun b => OnePoint.some (p, b) := by
  refine continuous_def.2 fun O hO => isOpen_iff_mem_nhds.2 ?_
  rintro ⟨p, b⟩ hpb
  have key : (∞ : OnePoint (P × B)) ∈ O → ∃ C, IsCompact C ∧ ∀ q ∉ C, OnePoint.some q ∈ O :=
    fun h => ⟨_, ((isOpen_iff_of_mem h).1 hO).2, fun q hq => by simpa using hq⟩
  induction p using OnePoint.rec with
  | infty =>
    obtain ⟨C, hC, hCO⟩ := key hpb
    refine Filter.mem_of_superset ((((isOpen_compl_image_coe.2
      ⟨(hC.image continuous_fst).isClosed, hC.image continuous_fst⟩)).prod isOpen_univ).mem_nhds
      ⟨infty_notMem_image_coe, trivial⟩) ?_
    rintro ⟨p', b'⟩ ⟨hp', -⟩
    induction p' using OnePoint.rec with
    | infty => exact hpb
    | coe p' =>
      induction b' using OnePoint.rec with
      | infty => exact hpb
      | coe b' => exact hCO _ fun hm => hp' ⟨p', ⟨_, hm, rfl⟩, rfl⟩
  | coe p =>
    induction b using OnePoint.rec with
    | infty =>
      obtain ⟨C, hC, hCO⟩ := key hpb
      refine Filter.mem_of_superset ((isOpen_univ.prod (isOpen_compl_image_coe.2
        ⟨(hC.image continuous_snd).isClosed, hC.image continuous_snd⟩)).mem_nhds
        ⟨trivial, infty_notMem_image_coe⟩) ?_
      rintro ⟨p', b'⟩ ⟨-, hb'⟩
      induction p' using OnePoint.rec with
      | infty => exact hpb
      | coe p' =>
        induction b' using OnePoint.rec with
        | infty => exact hpb
        | coe b' => exact hCO _ fun hm => hb' ⟨b', ⟨_, hm, rfl⟩, rfl⟩
    | coe b =>
      have hO' := (isOpen_def.1 hO).2
      refine Filter.mem_of_superset ((isOpenEmbedding_coe.prodMap isOpenEmbedding_coe).isOpenMap _
        hO' |>.mem_nhds ⟨(p, b), hpb, rfl⟩) ?_
      rintro _ ⟨⟨p', b'⟩, hq, rfl⟩
      exact hq

/-- A level and its complement in a larger level add up to the larger level, bijectively. -/
theorem bijective_coprod_inclusion {V W : Submodule ℝ U'} [FiniteDimensional ℝ V] (h : V ≤ W) :
    Function.Bijective ((Submodule.inclusion h).coprod
      (Submodule.inclusion (inf_le_left : W ⊓ Vᗮ ≤ W))) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨v, b⟩ e
    have e' : (v : U') + (b : U') = 0 := congrArg Subtype.val e
    have hv : (v : U') = 0 := Submodule.disjoint_def.1 V.orthogonal_disjoint _ v.2
      (by rw [eq_neg_of_add_eq_zero_left e']; exact neg_mem b.2.2)
    exact Prod.ext (Subtype.ext hv) (Subtype.ext (by simpa [hv] using e'))
  · intro w
    obtain ⟨v, hv, z, hz, e⟩ := V.exists_add_mem_mem_orthogonal (w : U')
    exact ⟨(⟨v, hv⟩, ⟨z, by
      rw [show z = (w : U') - v by rw [e]; abel]
      exact sub_mem w.2 (h hv), hz⟩), Subtype.ext e.symm⟩

/-- Adding a point of the complement identifies a Thom space at a higher level. -/
def addEquiv {W W' : allLevels U'} (h : W.1 ≤ W'.1) : (W.1 × ↥(W'.1 ⊓ W.1ᗮ)) ≃ₜ W'.1 :=
  have : FiniteDimensional ℝ W.1 := W.2
  have : FiniteDimensional ℝ W'.1 := W'.2
  (LinearEquiv.ofBijective _ (bijective_coprod_inclusion h)).toContinuousLinearEquiv.toHomeomorph

/-- The identification adds the two coordinates. -/
theorem addEquiv_apply {W W' : allLevels U'} (h : W.1 ≤ W'.1) (w : W.1) (b : ↥(W'.1 ⊓ W.1ᗮ)) :
    (addEquiv h (w, b) : U') = w + b :=
  rfl

/-- A point lies in a Thom space exactly when its translate does. -/
theorem translate_iff {W W' : allLevels U'} (h : W.1 ≤ W'.1) (c : G.Cell W)
    (q : (G.T × W.1) × ↥(W'.1 ⊓ W.1ᗮ)) :
    (q.1.1 ∈ c.2.1 ∧ (q.1.2 : U') ∈ (G.level q.1.1 c.1).1ᗮ) ↔
      (q.1.1 ∈ c.2.1 ∧ (addEquiv h (q.1.2, q.2) : U') ∈ (G.level q.1.1 c.1).1ᗮ) := by
  refine and_congr_right fun hq => ?_
  rw [addEquiv_apply, Submodule.add_mem_iff_left _
    (Submodule.orthogonal_le (c.2.2.2 _ hq) q.2.2.2)]

/-- Translation is a homeomorphism of a Thom space times a complement onto the translated one. -/
def translateHomeomorph {W W' : allLevels U'} (h : W.1 ≤ W'.1) (c : G.Cell W) :
    G.Thom c.2.1 c.1 W × ↥(W'.1 ⊓ W.1ᗮ) ≃ₜ G.Thom c.2.1 c.1 W' where
  toFun q := Thom.translate G h c q.1 q.2
  invFun z := (⟨(z.1.1, ((addEquiv h).symm z.1.2).1), z.2.1, ((G.translate_iff h c
      ((z.1.1, ((addEquiv h).symm z.1.2).1), ((addEquiv h).symm z.1.2).2)).2
      ⟨z.2.1, by rw [(addEquiv h).apply_symm_apply]; exact z.2.2⟩).2⟩,
    ((addEquiv h).symm z.1.2).2)
  left_inv q := by
    have e : (addEquiv h).symm (Thom.translate G h c q.1 q.2).1.2 = (q.1.1.2, q.2) :=
      (addEquiv h).injective (((addEquiv h).apply_symm_apply _).trans
        (Subtype.ext (addEquiv_apply h q.1.1.2 q.2).symm))
    refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) ?_
    · exact congrArg Prod.fst e
    · exact (congrArg Prod.snd e :)
  right_inv z := Subtype.ext (Prod.ext rfl (Subtype.ext (congrArg Subtype.val
    ((addEquiv h).apply_symm_apply z.1.2))))
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _
    exact Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) ?_
    · exact continuous_fst.comp continuous_subtype_val
    · exact continuous_fst.comp ((addEquiv h).symm.continuous.comp
        (continuous_snd.comp continuous_subtype_val))
    · exact continuous_snd.comp ((addEquiv h).symm.continuous.comp
        (continuous_snd.comp continuous_subtype_val))

/-- The structure map on cells. -/
def preTranslate {W W' : allLevels U'} (h : W.1 ≤ W'.1) (e : G.Pre W)
    (b : OnePoint ↥(W'.1 ⊓ W.1ᗮ)) :
    Quot (G.Rel W') :=
  e.elim (fun _ => Quot.mk _ (Sum.inl PUnit.unit)) fun p =>
    p.2.1.elim (Quot.mk _ (Sum.inl PUnit.unit)) fun z =>
      b.elim (Quot.mk _ (Sum.inl PUnit.unit)) fun b =>
        Quot.mk _ (G.point (Cell.incl G h p.1) (Thom.translate G h p.1 z b) p.2.2)

/-- The translation respects the relation on cells. -/
theorem preTranslate_rel {W W' : allLevels U'} (h : W.1 ≤ W'.1) (b : OnePoint ↥(W'.1 ⊓ W.1ᗮ))
    {e e' : G.Pre W} (r : G.Rel W e e') : G.preTranslate h e b = G.preTranslate h e' b := by
  induction b using OnePoint.rec with
  | infty =>
    have key : ∀ e, G.preTranslate h e ∞ = Quot.mk (G.Rel W') (Sum.inl PUnit.unit) := by
      rintro (_ | ⟨c, z, x⟩)
      · rfl
      · induction z using OnePoint.rec <;> rfl
    rw [key, key]
  | coe b =>
    cases r with
    | infty c x => rfl
    | base c z x hx => exact Quot.sound (.base (Cell.incl G h c) _ x hx)
    | cell c c' z z' x x' hi ht hw hx =>
      exact Quot.sound (.cell (Cell.incl G h c) (Cell.incl G h c') _ _ x x' hi ht
        (Subtype.ext (congrArg (fun w : W.1 => (w : U') + b) hw)) hx)
    | translate c c' z z' x x' a hr hw =>
      refine Quot.sound (.translate (Cell.incl G h c) (Cell.incl G h c') _ _ x x' a hr ?_)
      change (z'.1.2 : U') + b = a + ((z.1.2 : U') + b)
      rw [hw, add_assoc]

/-- Translation on a single cell, read on the one-point compactifications. -/
theorem continuous_preTranslate_cell {W W' : allLevels U'} (h : W.1 ≤ W'.1) (c : G.Cell W) :
    Continuous fun p : (OnePoint (G.Thom c.2.1 c.1 W) × G.pts c.1) × OnePoint ↥(W'.1 ⊓ W.1ᗮ) =>
      G.preTranslate h (Sum.inr ⟨c, p.1⟩) p.2 := by
  have hc : Continuous fun p : (OnePoint (G.Thom c.2.1 c.1 W) × G.pts c.1) ×
      OnePoint ↥(W'.1 ⊓ W.1ᗮ) =>
      (Quot.mk (G.Rel W') (Sum.inr ⟨Cell.incl G h c,
        (OnePoint.map (G.translateHomeomorph h c) (p.1.1.elim ∞ fun z => p.2.elim ∞ fun b =>
          OnePoint.some (z, b)), p.1.2)⟩) : Quot (G.Rel W')) :=
    continuous_quot_mk.comp (continuous_inr.comp (continuous_sigmaMk.comp
      (((Homeomorph.onePointCongr (G.translateHomeomorph h c)).continuous.comp
        (continuous_onePointSmash.comp ((continuous_fst.comp continuous_fst).prodMk
          continuous_snd))).prodMk (continuous_snd.comp continuous_fst))))
  refine (continuous_congr fun p => ?_).1 hc
  obtain ⟨⟨z, x⟩, b⟩ := p
  induction z using OnePoint.rec with
  | infty => exact Quot.sound (.infty (Cell.incl G h c) x)
  | coe z =>
    induction b using OnePoint.rec with
    | infty => exact Quot.sound (.infty (Cell.incl G h c) x)
    | coe b => rfl

/-- The translation is continuous on the quotient. -/
theorem continuous_preTranslate {W W' : allLevels U'} (h : W.1 ≤ W'.1) :
    Continuous fun p : Quot (G.Rel W) × OnePoint ↥(W'.1 ⊓ W.1ᗮ) =>
      Quot.liftOn p.1 (fun e => G.preTranslate h e p.2) fun _ _ => G.preTranslate_rel h p.2 := by
  have : FiniteDimensional ℝ W'.1 := W'.2
  have : FiniteDimensional ℝ ↥(W'.1 ⊓ W.1ᗮ) :=
    Submodule.finiteDimensional_of_le (inf_le_left : W'.1 ⊓ W.1ᗮ ≤ W'.1)
  refine isQuotientMap_quot_mk.continuous_lift_prod_left ?_
  refine (Homeomorph.sumProdDistrib.symm.comp_continuous_iff').1 ?_
  refine continuous_sum_dom.2 ⟨continuous_const, ?_⟩
  refine (Homeomorph.sigmaProdDistrib.symm.comp_continuous_iff').1 ?_
  exact continuous_sigma fun c => G.continuous_preTranslate_cell h c

/-- The prespectrum of the generators and relations. -/
def prespectrum : Prespectrum.{u, u} (allLevels U') where
  space W := Quot (G.Rel W)
  base W := Quot.mk _ (Sum.inl PUnit.unit)
  structureMap W W' h := ⟨_, G.continuous_preTranslate h⟩
  structureMap_base W W' h b := rfl
  structureMap_infty W W' h := Quot.ind fun e => by
    rcases e with _ | ⟨c, z, x⟩
    · rfl
    · induction z using OnePoint.rec <;> rfl
  structureMap_self W := Quot.ind fun e => by
    rcases e with _ | ⟨c, z, x⟩
    · rfl
    · induction z using OnePoint.rec with
      | infty => exact (Quot.sound (.infty c x)).symm
      | coe z =>
        exact Quot.sound (.cell (Cell.incl G le_rfl c) c
          (Thom.translate G le_rfl c z 0) z x x rfl rfl
          (Subtype.ext (add_zero (z.1.2 : U'))) HEq.rfl)
  structureMap_trans W₁ W₂ W₃ h₁₂ h₂₃ e a b := by
    induction e using Quot.ind with
    | mk e =>
      rcases e with _ | ⟨c, z, x⟩
      · rfl
      · induction z using OnePoint.rec with
        | infty => rfl
        | coe z =>
          exact Quot.sound (.cell (Cell.incl G h₂₃ (Cell.incl G h₁₂ c))
            (Cell.incl G (h₁₂.trans h₂₃) c)
            (Thom.translate G h₂₃ (Cell.incl G h₁₂ c) (Thom.translate G h₁₂ c z a) b)
            (Thom.translate G (h₁₂.trans h₂₃) c z _) x x rfl rfl
            (Subtype.ext (add_assoc (z.1.2 : U') a b)) HEq.rfl)

/-- The one-parameter cell at the level of a generator. -/
def pointCell (t : G.T) (i : G.ι) : G.Cell (G.level t i) :=
  ⟨i, {t}, isCompact_singleton, fun s hs => by rw [Set.mem_singleton_iff.1 hs]⟩

/-- The origin of the one-parameter cell at the level of a generator. -/
def pointOrigin (t : G.T) (i : G.ι) :
    G.Thom (G.pointCell t i).2.1 (G.pointCell t i).1 (G.level t i) :=
  ⟨(t, 0), rfl, zero_mem _⟩

/-- The tautological values of the generators in their prespectrum. -/
def prespectrumPt (t : G.T) (i : G.ι) : C(G.pts i, G.prespectrum.space (G.level t i)) :=
  ⟨fun x => Quot.mk _ (G.point (G.pointCell t i) (G.pointOrigin t i) x),
    continuous_quot_mk.comp (continuous_inr.comp (continuous_sigmaMk.comp
      (continuous_const.prodMk continuous_id)))⟩

/-- The tautological values send a point of a cell to its class. -/
theorem thomValue_prespectrumPt (K : Set G.T) (hKc : IsCompact K) (i : G.ι) (W : allLevels U')
    (hK : ∀ t ∈ K, (G.level t i).1 ≤ W.1) (q : OnePoint (G.Thom K i W) × G.pts i) :
    G.thomValue (Y := G.prespectrum) G.prespectrumPt K i W hK q =
      Quot.mk _ (Sum.inr ⟨⟨i, K, hKc, hK⟩, q⟩) := by
  obtain ⟨z, x⟩ := q
  induction z using OnePoint.rec with
  | infty => exact (Quot.sound (.infty (⟨i, K, hKc, hK⟩ : G.Cell W) x)).symm
  | coe z =>
    exact Quot.sound (.cell (Cell.incl G (hK _ z.2.1) (G.pointCell z.1.1 i)) ⟨i, K, hKc, hK⟩
      (Thom.translate G (hK _ z.2.1) (G.pointCell z.1.1 i) (G.pointOrigin z.1.1 i)
        ⟨z.1.2, z.1.2.2, z.2.2⟩) z x x rfl rfl (Subtype.ext (zero_add (z.1.2 : U'))) HEq.rfl)

/-- The tautological family of values in the prespectrum. -/
def prespectrumHom : G.Hom G.prespectrum where
  pt := G.prespectrumPt
  pt_base t i x hx := Quot.sound (.base (G.pointCell t i) (G.pointOrigin t i) x hx)
  pt_rel {p q a} h := Quot.sound (.translate (G.pointCell q.1 q.2.1)
    (Cell.incl G (G.rel_le h) (G.pointCell p.1 p.2.1)) (G.pointOrigin q.1 q.2.1)
    (Thom.translate G (G.rel_le h) (G.pointCell p.1 p.2.1) (G.pointOrigin p.1 p.2.1)
      ⟨a, G.rel_mem h⟩) q.2.2 p.2.2 a h
    (show (0 : U') + a = a + 0 by simp))
  continuous_thom K hKc i W hK :=
    (continuous_congr (G.thomValue_prespectrumPt K hKc i W hK)).2
      (continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk))

variable {G}

/-- The composite of a family of values with a map of prespectra. -/
def Hom.push {Y Z : Prespectrum.{u, u} (allLevels U')} (η : G.Hom Y) (f : Y ⟶ Z) : G.Hom Z where
  pt t i := (f.map _).comp (η.pt t i)
  pt_base t i x hx := (congrArg (f.map _) (η.pt_base t i x hx)).trans (f.map_base _)
  pt_rel h := (congrArg (f.map _) (η.pt_rel h)).trans (f.map_structureMap _ _ _ _)
  continuous_thom K hKc i W hK := by
    refine (continuous_congr fun q => ?_).2 ((f.map W).continuous.comp
      (η.continuous_thom K hKc i W hK))
    obtain ⟨z, x⟩ := q
    induction z using OnePoint.rec with
    | infty => exact (f.map_base W).symm
    | coe z =>
      exact (f.map_structureMap (G.level z.1.1 i) W (hK _ z.2.1)
        (η.pt z.1.1 i x, OnePoint.some ⟨z.1.2, z.1.2.2, z.2.2⟩)).symm

/-- The value of a family on the cells. -/
def Hom.preValue {Y : Prespectrum.{u, u} (allLevels U')} (η : G.Hom Y) {W : allLevels U'}
    : G.Pre W → Y.space W :=
  Sum.elim (fun _ => Y.base W) fun p => G.thomValue η.pt p.1.2.1 p.1.1 W p.1.2.2.2 p.2

/-- The value of a family respects the relation on cells. -/
theorem Hom.preValue_rel {Y : Prespectrum.{u, u} (allLevels U')} (η : G.Hom Y) {W : allLevels U'}
    {e e' : G.Pre W}
    (r : G.Rel W e e') : η.preValue e = η.preValue e' := by
  cases r with
  | infty c x => rfl
  | base c z x hx =>
    exact (congrArg (fun y => Y.structureMap _ W _ (y, _)) (η.pt_base _ _ x hx)).trans
      (Y.structureMap_base _ _ _ _)
  | cell c c' z z' x x' hi ht hw hx =>
    obtain ⟨i, K⟩ := c
    obtain ⟨i', K'⟩ := c'
    obtain ⟨⟨t, w⟩, hz⟩ := z
    obtain ⟨⟨t', w'⟩, hz'⟩ := z'
    dsimp only at hi ht hw
    subst hi ht hw
    cases eq_of_heq hx
    rfl
  | translate c c' z z' x x' a h hw =>
    change Y.structureMap _ W _ (η.pt z.1.1 c.1 x, _) =
      Y.structureMap _ W _ (η.pt z'.1.1 c'.1 x', _)
    rw [η.pt_rel h, Y.structureMap_trans]
    exact congrArg (fun b => Y.structureMap _ W _ (η.pt z'.1.1 c'.1 x', OnePoint.some b))
      (Subtype.ext hw.symm)

/-- The map out of the prespectrum of the generators given by a family of values. -/
def Hom.lift {Y : Prespectrum.{u, u} (allLevels U')} (η : G.Hom Y) : G.prespectrum ⟶ Y where
  map W := ⟨Quot.lift η.preValue fun _ _ => η.preValue_rel, isQuotientMap_quot_mk.continuous_iff.2
    (continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun c =>
      η.continuous_thom c.2.1 c.2.2.1 c.1 W c.2.2.2⟩)⟩
  map_base _ := rfl
  map_structureMap W W' h := fun ⟨e, b⟩ => by
    induction e using Quot.ind with
    | mk e =>
      rcases e with _ | ⟨c, z, x⟩
      · exact (Y.structureMap_base W W' h b).symm
      · induction z using OnePoint.rec with
        | infty => exact (Y.structureMap_base W W' h b).symm
        | coe z =>
          induction b using OnePoint.rec with
          | infty => exact (Y.structureMap_infty W W' h _).symm
          | coe b =>
            exact (Y.structureMap_trans (G.level z.1.1 c.1) W W' (c.2.2.2 _ z.2.1) h
              (η.pt z.1.1 c.1 x) ⟨z.1.2, z.1.2.2, z.2.2⟩ b).symm

/-- The induced map of prespectra extends the family. -/
theorem Hom.lift_pt {Y : Prespectrum.{u, u} (allLevels U')} (η : G.Hom Y) (t : G.T) (i : G.ι)
    (x : G.pts i) :
    η.lift.map (G.level t i) (G.prespectrumPt t i x) = η.pt t i x := by
  change Y.structureMap (G.level t i) (G.level t i) _ (η.pt t i x, OnePoint.some ⟨0, _⟩) = _
  exact Y.structureMap_self _ _

/-- Maps out of the prespectrum of the generators agree when they agree on the generators. -/
theorem prespectrum_hom_ext {Y : Prespectrum.{u, u} (allLevels U')} {f f' : G.prespectrum ⟶ Y}
    (h : ∀ t i x, f.map (G.level t i) (G.prespectrumPt t i x) =
      f'.map (G.level t i) (G.prespectrumPt t i x)) : f = f' := by
  refine Prespectrum.Hom.ext (funext fun W => ContinuousMap.ext fun e => ?_)
  induction e using Quot.ind with
  | mk e =>
    rcases e with _ | ⟨⟨i, K, hKc, hK⟩, z, x⟩
    · exact (f.map_base W).trans (f'.map_base W).symm
    · rw [show (Quot.mk (G.Rel W) (Sum.inr ⟨⟨i, K, hKc, hK⟩, (z, x)⟩)) =
        G.thomValue (Y := G.prespectrum) G.prespectrumPt K i W hK (z, x) from
          (G.thomValue_prespectrumPt K hKc i W hK (z, x)).symm]
      induction z using OnePoint.rec with
      | infty => exact (f.map_base W).trans (f'.map_base W).symm
      | coe z =>
        let p : G.prespectrum.space (G.level z.1.1 i) × OnePoint ↥(W.1 ⊓ (G.level z.1.1 i).1ᗮ) :=
          (G.prespectrumPt z.1.1 i x, OnePoint.some ⟨z.1.2, z.1.2.2, z.2.2⟩)
        exact (f.map_structureMap (G.level z.1.1 i) W (hK _ z.2.1) p).trans
          ((congrArg (fun y => Y.structureMap _ W (hK _ z.2.1) (y, p.2)) (h _ i x)).trans
            (f'.map_structureMap (G.level z.1.1 i) W (hK _ z.2.1) p).symm)

variable (G)

/-- The spectrum of the generators and relations. -/
def spectrum : Spectrum.{u, u} (allLevels U') := G.prespectrum.spectrification

/-- The universal family of values. -/
def spectrumHom : G.Hom G.spectrum.obj :=
  G.prespectrumHom.push G.prespectrum.toSpectrification

variable {G}

/-- The map of spectra given by a family of values in a spectrum. -/
def Hom.desc {Y : Spectrum.{u, u} (allLevels U')} (η : G.Hom Y.obj) : G.spectrum ⟶ Y :=
  Prespectrum.descend η.lift

/-- The induced map of spectra extends the family. -/
theorem Hom.desc_pt {Y : Spectrum.{u, u} (allLevels U')} (η : G.Hom Y.obj) (t : G.T) (i : G.ι)
    (x : G.pts i) :
    η.desc.hom.map (G.level t i) (G.spectrumHom.pt t i x) = η.pt t i x :=
  (congrArg (fun f : G.prespectrum ⟶ Y.obj => f.map (G.level t i) (G.prespectrumPt t i x))
    (Prespectrum.toSpectrification_descend η.lift)).trans (η.lift_pt t i x)

/-- Maps out of the spectrum of the generators agree when they agree on the generators. -/
theorem spectrum_hom_ext {Y : Spectrum.{u, u} (allLevels U')} {φ φ' : G.spectrum ⟶ Y}
    (h : ∀ t i x, φ.hom.map (G.level t i) (G.spectrumHom.pt t i x) =
      φ'.hom.map (G.level t i) (G.spectrumHom.pt t i x)) : φ = φ' :=
  Prespectrum.spectrification_hom_ext (prespectrum_hom_ext h)

variable (G)

/-- **The universal property**: every family of values in a spectrum is the composite of the
universal one with a unique map of spectra. -/
theorem existsUnique_desc (Y : Spectrum.{u, u} (allLevels U')) (η : G.Hom Y.obj) :
    ∃! φ : G.spectrum ⟶ Y,
      ∀ t i x, φ.hom.map (G.level t i) (G.spectrumHom.pt t i x) = η.pt t i x :=
  ⟨η.desc, η.desc_pt, fun _ h => spectrum_hom_ext fun t i x =>
    (h t i x).trans (η.desc_pt t i x).symm⟩

end SpectrumGenerators

end FoundationalLemmas
