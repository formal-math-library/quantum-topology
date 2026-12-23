/-
The lasagna machine over a commutative ring: link theory (foam homology).
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.LinkTheory
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.SpaceFunctor

/-!
# Over a commutative ring: link theory

The statements of
`Canon.Lemmas.FloerLinks.Ball.CoordChange.LinkTheory`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `column`: the column of a homological degree in the homology of a link.
* `coarsePart`: the classes of a column whose quantum degree `q` has `-(q / (N - 1)) = j`.
* `component`: the component of a bidegree.
* `part_le_ker_component`: a class has no component outside its bidegree.
-/

open FoamCat Knot CategoryTheory Lasagna Lasagna.GlTwo
open scoped Manifold ContDiff DirectSum Real

noncomputable section

open FloerLinks FloerLinks.Ball

namespace KhovanovStudies.RingMachine

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {N : ℕ} {k : Type} [CommRing k] {n n₀ n₁ n₂ : ℕ} {A B : Link (𝓡 3) E₃ n}
  {K : Link (𝓡 3) E₃ n₀} {K' : Link (𝓡 3) E₃ n₁} {K'' : Link (𝓡 3) E₃ n₂}

/-- The column of a homological degree in the homology of a link. -/
def column (L : Link (𝓡 3) E₃ n) (h : ℤ) : Submodule k (LinkKhR N k L) :=
  ⨆ q, LinkKhR.part L (h, q)

/-- The classes of a column whose quantum degree `q` has `-(q / (N - 1)) = j`. -/
def coarsePart (L : Link (𝓡 3) E₃ n) (h j : ℤ) : Submodule k (LinkKhR N k L) :=
  ⨆ (q : ℤ) (_ : -(q / ((N : ℤ) - 1)) = j), LinkKhR.part L (h, q)

set_option maxSynthPendingDepth 3 in
/-- The component of a bidegree. -/
def component (L : Link (𝓡 3) E₃ n) (p : ℤ × ℤ) :
    LinkKhR N k L →ₗ[k] ↥(LinkKhR.family N k L p) :=
  DirectSum.component k (ℤ × ℤ) (fun i => ↥(LinkKhR.family N k L i)) p

/-- A class has no component outside its bidegree. -/
theorem part_le_ker_component (L : Link (𝓡 3) E₃ n) {p q : ℤ × ℤ} (h : p ≠ q) :
    LinkKhR.part (N := N) (k := k) L p ≤ LinearMap.ker (component L q) := by
  classical
  rintro _ ⟨y, rfl⟩
  exact (DirectSum.component.of k (M := fun i => ↥(LinkKhR.family N k L i)) q p y).trans
    (dif_neg h)

/-- The parts of the quantum degrees give the column. -/
theorem isInternal_coarsePart (L : Link (𝓡 3) E₃ n) (h : ℤ) :
    DirectSum.IsInternal fun j =>
      (coarsePart (N := N) (k := k) L h j).comap (column L h).subtype := by
  classical
  have hle : ∀ j, coarsePart (N := N) (k := k) L h j ≤ column L h := fun j =>
    iSup₂_le fun q _ => le_iSup (fun q => LinkKhR.part (N := N) (k := k) L (h, q)) q
  have hker : ∀ j q, -(q / ((N : ℤ) - 1)) ≠ j →
      coarsePart (N := N) (k := k) L h j ≤ LinearMap.ker (component L (h, q)) := fun j q hq =>
    iSup₂_le fun q' hq' => part_le_ker_component L fun e => hq ((Prod.mk.inj e).2 ▸ hq')
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · refine fun j => Submodule.disjoint_def.2 fun x hx hx' =>
      Subtype.ext (DirectSum.ext_component k fun p => ?_)
    refine Eq.trans ?_ (map_zero (component (N := N) (k := k) L p)).symm
    show component L p x.1 = 0
    by_cases hp : p.1 = h
    · obtain ⟨p₁, q⟩ := p
      obtain rfl : p₁ = h := hp
      by_cases hq : -(q / ((N : ℤ) - 1)) = j
      · have key : (⨆ (i) (_ : i ≠ j), (coarsePart (N := N) (k := k) L p₁ i).comap
            (column L p₁).subtype) ≤
            (LinearMap.ker (component L (p₁, q))).comap (column L p₁).subtype :=
          iSup₂_le fun i hi => Submodule.comap_mono (hker i q fun e => hi (e.symm.trans hq))
        exact key hx'
      · exact hker j q hq hx
    · have key : column (N := N) (k := k) L h ≤ LinearMap.ker (component L p) :=
        iSup_le fun q => part_le_ker_component L fun e => hp (congrArg Prod.fst e).symm
      exact key x.2
  · refine Submodule.map_injective_of_injective (column (N := N) (k := k) L h).subtype_injective ?_
    rw [Submodule.map_iSup, Submodule.map_subtype_top]
    refine le_antisymm (iSup_le fun j => Submodule.map_comap_le _ _ |>.trans (hle j))
      (iSup_le fun q => ?_)
    refine le_trans (fun x hx => ?_)
      (le_iSup (fun j => ((coarsePart (N := N) (k := k) L h j).comap (column L h).subtype).map
        (column L h).subtype) (-(q / ((N : ℤ) - 1))))
    have hxj : x ∈ coarsePart L h (-(q / ((N : ℤ) - 1))) :=
      Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem rfl hx)
    exact ⟨⟨x, hle _ hxj⟩, hxj, rfl⟩

variable (hM : HasLinkMaps N k)

/-- The map of a link cobordism. -/
def linkMap (S : LinkCobordism K K') : LinkKhR N k K →ₗ[k] LinkKhR N k K' :=
  (hM.existsUnique S).choose

theorem isKhRMap_linkMap (S : LinkCobordism K K') : IsKhRMap N k S (linkMap hM S) :=
  (hM.existsUnique S).choose_spec.1

theorem linkMap_eq {S : LinkCobordism K K'} {g : LinkKhR N k K →ₗ[k] LinkKhR N k K'}
    (hg : IsKhRMap N k S g) : linkMap hM S = g :=
  (hM.existsUnique S).unique (isKhRMap_linkMap hM S) hg

theorem linkMap_isotopic {S T : LinkCobordism K K'} (h : S.IsotopicB T) :
    linkMap hM S = linkMap hM T :=
  (linkMap_eq hM (hM.isotopic h (isKhRMap_linkMap hM S))).symm

theorem linkMap_stack (S : LinkCobordism K K') (T : LinkCobordism K' K'') :
    linkMap hM (S.stack T) = linkMap hM T ∘ₗ linkMap hM S :=
  linkMap_eq hM (hM.stack (isKhRMap_linkMap hM S) (isKhRMap_linkMap hM T))

theorem linkMap_cylinder : linkMap hM (LinkCobordism.cylinder K) = LinearMap.id :=
  linkMap_eq hM (hM.cylinder K)

/-- **Tracks of isotopies that are isotopic in the sphere have one map**, however the components
of their ends are numbered and parametrised. -/
theorem linkMap_eq_of_toSphere (hblind : SphereBlind (linkFunctor hM n)) (f g : A.Isotopy B)
    (hfg : f.toSphere.IsIsotopic g.toSphere) {S T : LinkCobordism K K'} (hS : S.IsTrackOf f)
    (hT : T.IsTrackOf g) : linkMap hM S = linkMap hM T := by
  obtain ⟨e, he⟩ := hS.1
  obtain ⟨g', hg'⟩ := exists_reversed_isotopy g
  set h := f.trans g'
  let P : LinkCobordism A K := (Link.Isotopy.refl A).track e he
  let S₀ : LinkCobordism A B := f.track (Equiv.refl _) fun _ _ => rfl
  let T₀ : LinkCobordism A B := g.track (Equiv.refl _) fun _ _ => rfl
  have hS₀ : S₀.IsTrackOf f := f.isTrackOf_track _ _
  have hT₀ : T₀.IsTrackOf g := g.isTrackOf_track _ _
  -- both loops sweep out `f` and then `g` backwards
  have hlev : ∀ t x, (t ≤ 1 / 2 ∧ x ∈ (f.toFun (2 * t)).carrier ∨
      1 / 2 ≤ t ∧ x ∈ (g.toFun (1 - (2 * t - 1))).carrier) ↔ x ∈ (h.toFun t).carrier := by
    intro t x
    rw [← hg']
    exact (isTrackOf_stack hS₀ (g'.isTrackOf_track (Equiv.refl _) fun _ _ => rfl)).2 t x
  have hX : ∀ t x, (x, t) ∈ (S.stack T.reverse).carrier ↔ x ∈ (h.toFun t).carrier := fun t x => by
    show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ S.carrier ∨ 1 / 2 ≤ t ∧ (x, 1 - (2 * t - 1)) ∈ T.carrier) ↔ _
    rw [hS.2, hT.2]
    exact hlev t x
  have hX₀ : ∀ t x, (x, t) ∈ (S₀.stack T₀.reverse).carrier ↔ x ∈ (h.toFun t).carrier :=
    fun t x => hlev t x
  obtain ⟨ε₀, hε₀, h0⟩ := h.start'
  obtain ⟨ε₁, hε₁, h1⟩ := h.finish'
  have hbot : ∀ s ≤ 0, (h.toFun s).carrier = A.carrier := fun s hs => by rw [h0 s (by linarith)]
  have htop : ∀ s, 1 ≤ s → (h.toFun s).carrier = A.carrier := fun s hs => by
    rw [h1 s (by linarith), h.carrier_toFun_one]
  -- the loop before or after a rest is the same loop
  have hiso : (P.stack (S.stack T.reverse)).IsotopicB ((S₀.stack T₀.reverse).stack P) := by
    refine isotopicB_of_homotopic_carriers _ _
      (H := fun r t => h.toFun (2 * t - 1 + Real.smoothTransition r))
      (fun i => contDiff_toFun_comp h
        (g := fun p : ℝ × ℝ => 2 * p.2 - 1 + Real.smoothTransition p.1)
        (((contDiff_const.mul contDiff_snd).sub contDiff_const).add
          (Real.smoothTransition.contDiff.comp contDiff_fst)) i)
      (ε := min ε₀ ε₁ / 2) (by positivity) ?_ 0 1 (fun t x => ?_) fun t x => ?_
    · have := min_le_left ε₀ ε₁
      have := min_le_right ε₀ ε₁
      rintro r r' t (ht | ht)
      · rw [h0 _ (by linarith [Real.smoothTransition.le_one r]),
          h0 _ (by linarith [Real.smoothTransition.le_one r'])]
      · exact (h1 _ (by linarith [Real.smoothTransition.nonneg r])).trans
          (h1 _ (by linarith [Real.smoothTransition.nonneg r'])).symm
    · show (t ≤ 1 / 2 ∧ x ∈ A.carrier ∨ 1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ (S.stack T.reverse).carrier) ↔
        x ∈ (h.toFun (2 * t - 1 + Real.smoothTransition 0)).carrier
      rw [hX, Real.smoothTransition.zero, add_zero]
      by_cases ht : t ≤ 1 / 2
      · rw [hbot _ (by linarith)]
        exact ⟨fun o => o.elim And.right And.right, fun hx => Or.inl ⟨ht, hx⟩⟩
      · exact ⟨fun o => o.elim (fun o => absurd o.1 ht) And.right,
          fun hx => Or.inr ⟨(not_le.1 ht).le, hx⟩⟩
    · show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ (S₀.stack T₀.reverse).carrier ∨ 1 / 2 ≤ t ∧ x ∈ A.carrier) ↔
        x ∈ (h.toFun (2 * t - 1 + Real.smoothTransition 1)).carrier
      rw [hX₀, Real.smoothTransition.one, sub_add_cancel]
      by_cases ht : 1 / 2 ≤ t
      · rw [htop _ (by linarith)]
        exact ⟨fun o => o.elim And.right And.right, fun hx => Or.inr ⟨ht, hx⟩⟩
      · exact ⟨fun o => o.elim And.right (fun o => absurd o.1 ht),
          fun hx => Or.inl ⟨(not_le.1 ht).le, hx⟩⟩
  have hblindfg : linkMap hM S₀ = linkMap hM T₀ := by
    rw [linkMap_eq hM (isKhRMap_linkFunctor_map hM f hS₀),
      linkMap_eq hM (isKhRMap_linkFunctor_map hM g hT₀), hblind f g hfg]
  have e₁ := linkMap_isotopic hM hiso
  rw [linkMap_stack hM P, linkMap_stack hM (S₀.stack T₀.reverse), linkMap_stack hM S₀, hblindfg,
    ← linkMap_stack hM T₀, ← linkMap_isotopic hM (isotopicB_stack_reverse hT₀),
    linkMap_cylinder, LinearMap.comp_id] at e₁
  have hP : linkMap hM P ∘ₗ linkMap hM P.reverse = LinearMap.id := by
    rw [← linkMap_stack, ← linkMap_isotopic hM
      (isotopicB_reverse_stack ((Link.Isotopy.refl A).isTrackOf_track e he)), linkMap_cylinder]
  have hT' : linkMap hM T ∘ₗ linkMap hM T.reverse = LinearMap.id := by
    rw [← linkMap_stack, ← linkMap_isotopic hM (isotopicB_reverse_stack hT), linkMap_cylinder]
  have e₂ := congrArg (· ∘ₗ linkMap hM P.reverse) e₁
  simp only [LinearMap.comp_assoc, hP, LinearMap.comp_id, linkMap_stack] at e₂
  have e₃ := congrArg (linkMap hM T ∘ₗ ·) e₂
  simpa only [← LinearMap.comp_assoc, hT', LinearMap.id_comp, LinearMap.comp_id] using e₃

/-- A full turn has the identity as map. -/
theorem linkMap_turn (hturn : ForgetsTurns (linkFunctor hM n)) {M : Link (𝓡 3) E₃ n} (θ : ℝ → ℝ)
    {S : LinkCobordism M M} (h : IsTurnTrack (L := ⟨n, M⟩) (M := ⟨n, M⟩) (2 * π) θ S) :
    linkMap hM S = LinearMap.id := by
  obtain ⟨hθ, ⟨ε, hε, h0, h1⟩, hS⟩ := h
  have h₀ : turnMotion.move M 0 = M := by simpa using turnMotion_move_int M 0
  have h₁ := turnMotion_move_int M 1
  set f := Link.Isotopy.alongTo (turnMotion.isLinkFamily_move M) h₀ h₁
  have hcar : ∀ a x, x ∈ (turnMotion.move M a).carrier ↔ x ∈ turn a '' M.carrier := fun a x => by
    simp only [Link.mem_carrier, Set.mem_image, SpaceMotion.move_apply]
    constructor
    · rintro ⟨i, s, rfl⟩
      exact ⟨M i s, ⟨i, s, rfl⟩, turn_eq_axisTurn a _⟩
    · rintro ⟨_, ⟨i, s, rfl⟩, rfl⟩
      exact ⟨i, s, (turn_eq_axisTurn a _).symm⟩
  have hiso : S.IsotopicB (f.track (Equiv.refl _) fun _ _ => rfl) := by
    refine isotopicB_of_homotopic_carriers _ _
      (H := fun r t => turnMotion.move M
        ((1 - r) * θ t + r * (Link.Isotopy.profile t * (2 * π))))
      (fun i => ?_)
      (ε := min ε (1 / 3)) (by positivity) ?_ 0 1 (fun t x => ?_) fun t x => ?_
    · have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
          (1 - p.1) * θ p.2 + p.1 * (Link.Isotopy.profile p.2 * (2 * π)) :=
        ((contDiff_const.sub contDiff_fst).mul (hθ.comp contDiff_snd)).add
          (contDiff_fst.mul
            ((Link.Isotopy.contDiff_profile.comp contDiff_snd).mul contDiff_const))
      have := ((turnMotion.isLinkFamily_move M).comp hu) i
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
      exact this.contDiff
    · have := min_le_left ε (1 / 3)
      have := min_le_right ε (1 / 3 : ℝ)
      rintro r r' t (ht | ht)
      · simp [h0 t (by linarith), Link.Isotopy.profile_of_le (by linarith : t ≤ 1 / 3)]
      · rw [h1 t (by linarith), Link.Isotopy.profile_of_ge (by linarith : 2 / 3 ≤ t)]
        congr 1
        ring
    · simp only [sub_zero, one_mul, zero_mul, add_zero]
      exact (hS t x).trans (hcar _ x).symm
    · show x ∈ (f.toFun t).carrier ↔ _
      simp [f, Link.Isotopy.alongTo_apply]
  refine (linkMap_isotopic hM hiso).trans
    ((linkMap_eq hM (isKhRMap_linkFunctor_map hM f (f.isTrackOf_track _ _))).trans ?_)
  rw [← Link.IsotopyFunctor.segTo_eq_map (linkFunctor hM n)]
  exact congrArg ModuleCat.Hom.hom (hturn M 1 h₀ h₁)

/-- The map of a cobordism keeps the columns. -/
theorem linkMap_mem_column (S : LinkCobordism K K') (h : ℤ) :
    ∀ x ∈ column K h, linkMap hM S x ∈ column K' h := by
  show column K h ≤ (column K' h).comap (linkMap hM S)
  refine iSup_le fun q x hx => ?_
  have := hM.mem_part (isKhRMap_linkMap hM S) (h, q) x hx
  rw [Prod.mk_add_mk, add_zero] at this
  exact Submodule.mem_iSup_of_mem _ this

/-- **The homology of links of space, by columns, as a link homology in space.** -/
def linkTheory (hN : 2 ≤ N) (hblind : ∀ n, SphereBlind (linkFunctor hM n))
    (hturn : ∀ n, ForgetsTurns (linkFunctor hM n)) : SpaceTheory k where
  space L h := ModuleCat.of k (column (N := N) (k := k) L.2 h)
  part L h j := (coarsePart L.2 h j).comap (column L.2 h).subtype
  part_isInternal' L h := isInternal_coarsePart L.2 h
  map S h := (linkMap hM S).restrict (linkMap_mem_column hM S h)
  map_isotopic' S S' e := funext fun h =>
    LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (linkMap_isotopic hM e) x.1)
  map_cylinder' L h := LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun (linkMap_cylinder hM) x.1)
  map_stack' S S' h := LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun (linkMap_stack hM S S') x.1)
  map_part' {L M} S h j := by
    set χ := AlgebraicTopology.eulerCharacteristic S.surface
    have key : coarsePart (N := N) (k := k) L.2 h j ≤
        (coarsePart M.2 h (j + χ)).comap (linkMap hM S) := iSup₂_le fun q hq x hx => by
      have hx' := hM.mem_part (isKhRMap_linkMap hM S) (h, q) x hx
      rw [Prod.mk_add_mk, add_zero] at hx'
      refine Submodule.mem_iSup_of_mem (q + (1 - (N : ℤ)) * χ)
        (Submodule.mem_iSup_of_mem ?_ hx')
      rw [show q + (1 - (N : ℤ)) * χ = q + -χ * ((N : ℤ) - 1) by ring,
        Int.add_mul_ediv_right _ _ (by omega : ((N : ℤ) - 1) ≠ 0), ← hq]
      ring
    rintro _ ⟨x, hx, rfl⟩
    exact key hx
  map_toSphere' {_ _ _} f g {L M} S T hS hT hfg := funext fun h => LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun (linkMap_eq_of_toSphere hM (hblind _) f g hfg hS hT) x.1)
  map_turn' {L} θ S e h := LinearMap.ext fun x => Subtype.ext
    (LinearMap.congr_fun (linkMap_turn hM (hturn _) θ e) x.1)

end KhovanovStudies.RingMachine

end
