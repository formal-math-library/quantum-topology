import Canon.Lemmas.HigherFusion.Ribbon.Regions.Basic

/-!
# Laws of the composition of framed maps

Composition of framed maps of regions is associative and has units, and composites pull back to
composites.

## Main definitions

* `HigherFusion.Region.Map.id R`: the identity of a region.

## Main results

* `HigherFusion.Region.Map.comp_assoc`
* `HigherFusion.Region.Map.id_comp`, `HigherFusion.Region.Map.comp_id`
-/

open Set
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.Region.Map

variable {P Q : ParameterSpace} {R K N M : Region P}

/-- The set of a framed map lies in its region. -/
theorem subset (f : Map R K) : f.U ⊆ R.space := by
  obtain ⟨O, -, h⟩ := f.isFramedMap.exists_isOpen
  exact h.trans_subset inter_subset_right

/-- On its set the map of a composite is the composite map. -/
theorem comp_ψ (f : Map R K) (g : Map K N) {x : P.Space} (hx : x ∈ compSet f g) :
    (f.comp g).ψ x = g.ψ (f.toTarget x) :=
  indicator_of_mem (s := compSet f g) hx fun x => g.ψ (f.toTarget x)

/-- On its set the frames of a composite are the products. -/
theorem comp_frame (f : Map R K) (g : Map K N) {x : P.Space} (hx : x ∈ compSet f g)
    (t : unitInterval) : (f.comp g).frame x t = g.frame (f.toTarget x) t * f.frame x t :=
  congrFun (indicator_of_mem (s := compSet f g) hx
    fun x t => g.frame (f.toTarget x) t * f.frame x t) t

/-- Framed maps with the same set and the same values on it are equal. -/
theorem ext_of_mem {f g : Map R K} (hU : f.U = g.U) (hψ : ∀ x ∈ f.U, f.ψ x = g.ψ x)
    (hF : ∀ x ∈ f.U, ∀ t, f.frame x t = g.frame x t) : f = g := by
  refine Map.ext hU (funext fun x => ?_) (funext fun x => ?_)
  · by_cases hx : x ∈ f.U
    · exact hψ x hx
    · exact (f.isFramedMap.eq_zero x hx).1.trans
        (g.isFramedMap.eq_zero x fun h => hx (hU.ge h)).1.symm
  · by_cases hx : x ∈ f.U
    · exact funext (hF x hx)
    · exact (f.isFramedMap.eq_zero x hx).2.trans
        (g.isFramedMap.eq_zero x fun h => hx (hU.ge h)).2.symm

/-- Composition of framed maps is associative. -/
theorem comp_assoc (f : Map R K) (g : Map K N) (h : Map N M) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  have key : ∀ x ∈ compSet f g, (f.comp g).toTarget x = g.toTarget (f.toTarget x) := fun x hx =>
    Prod.ext (comp_ψ f g hx) rfl
  have hU : ∀ x, x ∈ compSet (f.comp g) h ↔ x ∈ compSet f (g.comp h) := fun x =>
    ⟨fun hx => ⟨hx.1.1, hx.1.2, (congrArg (· ∈ h.U) (key x hx.1)).mp hx.2⟩,
      fun hx => ⟨⟨hx.1, hx.2.1⟩, (congrArg (· ∈ h.U) (key x ⟨hx.1, hx.2.1⟩)).mpr hx.2.2⟩⟩
  refine ext_of_mem (Set.ext hU) (fun x hx => ?_) fun x hx t => ?_
  · have hx' := (hU x).1 hx
    exact (comp_ψ _ h hx).trans ((congrArg h.ψ (key x hx.1)).trans
      ((comp_ψ f _ hx').trans (comp_ψ g h hx'.2)).symm)
  · have hx' := (hU x).1 hx
    refine (comp_frame _ h hx t).trans (Eq.trans ?_ (comp_frame f _ hx' t).symm)
    rw [comp_frame f g hx.1 t, comp_frame g h hx'.2 t, key x hx.1, mul_assoc]

/-- The identity of a region is a framed map. -/
theorem isFramedMap_id (R : Region P) : IsFramedMap R R R.space (R.space.indicator Prod.fst)
    (R.space.indicator fun _ _ => 1) := by
  have hψ : ∀ x ∈ R.space, R.space.indicator Prod.fst x = x.1 := fun x hx => indicator_of_mem hx _
  have hF : ∀ x ∈ R.space, R.space.indicator
      (fun _ (_ : unitInterval) => (1 : Matrix (Fin 3) (Fin 3) ℝ)) x = fun _ => 1 :=
    fun x hx => indicator_of_mem hx _
  have hx' : ∀ x ∈ R.space, (R.space.indicator Prod.fst x, x.2) = x := fun x hx =>
    Prod.ext (hψ x hx) rfl
  have := P.t2Space
  constructor
  · exact ⟨univ, isOpen_univ, (univ_inter _).symm⟩
  · exact fun x hx => ⟨indicator_of_notMem hx _, indicator_of_notMem hx _⟩
  · exact fun x hx => (hx' x hx).symm ▸ hx
  · exact contDiff_fst.contDiffOn.congr fun v hv => hψ _ hv
  · exact continuousOn_const.congr fun z hz => congrFun (hF z.1 hz.1) z.2
  · intro x hx
    rw [hF x hx]
    refine ((hasFDerivAt_id x.1).hasFDerivWithinAt (s := {y | (y, x.2) ∈ R.space})).congr_fderiv ?_
      |>.congr (fun y hy => hψ (y, x.2) hy) (hψ x hx)
    ext v : 1
    simp
  · intro x hx t _
    simp [hF x hx]
  · exact fun x hx => congrFun (hF x hx) 1
  · exact fun x hx w => ⟨w, by simp [hF x hx]⟩
  · intro x hx h
    simp [hF x hx] at h
  · exact fun x hx h => ⟨(hx' x hx).symm ▸ h, fun v hv => by simp [hF x hx, hv], fun w =>
      ⟨![w 0, w 1, 0], by simp, by simp [hF x hx]⟩⟩
  · exact fun L hL hLc => ⟨L, hL, hLc, fun x hx hxL => (hx' x hx).symm ▸ hxL⟩
  · refine fun L hL hLc W hW hWc => Eq.mpr (congrArg IsCompact (Set.ext fun x => ?_))
      (hLc.inter hWc)
    exact ⟨fun h => ⟨h.2.1, hx' x h.1 ▸ h.2.2⟩, fun h => ⟨hW h.2, h.1, (hx' x (hW h.2)).symm ▸ h.2⟩⟩

/-- The identity of a region. -/
def id (R : Region P) : Map R R := ⟨_, _, _, isFramedMap_id R⟩

/-- The identity is the identity. -/
theorem id_ψ {x : P.Space} (hx : x ∈ R.space) : (id R).ψ x = x.1 :=
  indicator_of_mem (s := R.space) hx Prod.fst

/-- The frames of the identity are the identity. -/
theorem id_frame {x : P.Space} (hx : x ∈ R.space) (t : unitInterval) : (id R).frame x t = 1 :=
  congrFun (indicator_of_mem (M := unitInterval → Matrix (Fin 3) (Fin 3) ℝ) hx fun _ _ => 1) t

/-- The identity is a left unit. -/
theorem id_comp (f : Map R K) : (id R).comp f = f := by
  have key : ∀ x ∈ R.space, (id R).toTarget x = x := fun x hx => Prod.ext (id_ψ hx) rfl
  have h : ∀ x, x ∈ compSet (id R) f ↔ x ∈ f.U := fun x =>
    ⟨fun hx => (congrArg (· ∈ f.U) (key x hx.1)).mp hx.2,
      fun hx => ⟨f.subset hx, (congrArg (· ∈ f.U) (key x (f.subset hx))).mpr hx⟩⟩
  refine ext_of_mem (Set.ext h) (fun x hx => ?_) fun x hx t => ?_
  · exact (comp_ψ _ f hx).trans (congrArg f.ψ (key x hx.1))
  · rw [comp_frame _ f hx t, id_frame hx.1, mul_one, key x hx.1]

/-- The identity is a right unit. -/
theorem comp_id (f : Map R K) : f.comp (id K) = f := by
  have hK : ∀ x ∈ f.U, f.toTarget x ∈ K.space := f.isFramedMap.mapsTo
  refine ext_of_mem (Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, hK x hx⟩⟩)
    (fun x hx => ?_) fun x hx t => ?_
  · exact (comp_ψ f _ hx).trans (id_ψ (hK x hx.1))
  · rw [comp_frame f _ hx t, id_frame (hK x hx.1), one_mul]

end HigherFusion.Region.Map

end
