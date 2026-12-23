/-
Checked moves of the stretch between the second and the third slide, file 7.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.ThirdEnds
import Canon.Lemmas.Knot.CompanionChain.ThirdStates1

/-!
# Checked moves of the stretch between the second and the third slide, file 7

## Main results

* `Knot.CompanionChain.third_run7`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 7 of the stretch between the second and the third slide. -/
def thirdSteps7 : List Step := [
  .delete 1 1, .insert 1 2 (vertex 42931200000 85628400000 (-784176746000000)), .delete 1 1,
  .insert 1 56 (vertex 27351000000 72577700000 (-1805494800000)), .delete 1 1,
  .insert 1 115 (vertex 72197100000 28520200000 53005390970500000), .delete 1 1,
  .insert 1 112 (vertex 48686600000 28612100000 4611665294722310000000), .delete 1 1,
  .insert 1 14 (vertex 55533400000 27236500000 3334899572404266300000), .delete 1 1,
  .insert 1 2 (vertex 47441800000 26629400000 4917448474218557900000), .delete 1 1,
  .insert 1 116 (vertex 56983600000 44393700000 943316753700000), .delete 1 1,
  .insert 1 82 (vertex 44762200000 86392800000 (-675041938800000)), .delete 1 1,
  .insert 3 3 (vertex 26963300401 72442800916 (-2206901333)), .delete 3 4,
  .insert 3 0 (vertex 26963300000 72442801000 (-16888814915983)),
  .insert 2 2 (vertex 26963300000 72442800000 (-16888815600000)),
  .insert 3 2 (vertex 26963300721 72442800693 (-2206901431)), .delete 3 5,
  .insert 3 2 (vertex 27557199286 73036799300 (-2514300000)), .delete 3 5,
  .insert 3 4 (vertex 26963299302 72442800716 (-16888815110244)), .delete 3 5, .delete 3 1,
  .delete 2 1, .insert 3 3 (vertex 26963300693 72442800721 (-16888815590324)), .delete 3 1,
  .insert 3 0 (vertex 27557199293 73036799293 (-16884794499897)),
  .insert 2 0 (vertex 27557200000 73036800000 (-16884794500000)), .delete 3 1, .delete 2 1,
  .insert 1 21 (vertex (-18777400000) (-14567900000) 2298973940500000), .delete 1 1,
  .insert 1 1 (vertex 42931200000 85628400000 (-797341090700000)), .delete 1 1,
  .insert 1 1 (vertex 27450900000 72574400000 (-1326978400000)), .delete 1 1,
  .insert 1 0 (vertex 27442100000 72565900000 (-1491845400000)), .delete 1 1,
  .insert 1 0 (vertex 27432900000 72557000000 (-1479781900000)), .delete 1 1,
  .insert 1 0 (vertex 27424300000 72548600000 (-1294809200000)), .delete 1 1,
  .insert 1 0 (vertex 27417200000 72541800000 (-961054000000)), .delete 1 1,
  .insert 1 0 (vertex 27412600000 72537500000 (-510685600000)), .delete 1 1,
  .insert 1 0 (vertex 27410900000 72536100000 804229300000), .delete 1 1,
  .insert 1 0 (vertex 27233700000 72713300000 (-482537600000)), .delete 1 1,
  .insert 1 1 (vertex 27056500000 72890500000 804229300000), .delete 1 1,
  .insert 1 0 (vertex 27057900000 72892200000 (-510685600000)), .delete 1 1,
  .insert 1 0 (vertex 27062300000 72896800000 (-961054000000)), .delete 1 1,
  .insert 1 0 (vertex 27069000000 72903900000 (-1294809200000)), .delete 1 1,
  .insert 1 0 (vertex 27077400000 72912500000 (-1479781900000)), .delete 1 1,
  .insert 1 0 (vertex 27086300000 72921700000 (-1491845400000)), .delete 1 1,
  .insert 1 0 (vertex 27094800000 72930500000 (-1326978400000)), .delete 1 1,
  .insert 1 0 (vertex 27101800000 72937800000 (-1005286600000)), .delete 1 1,
  .insert 1 0 (vertex 42930500000 85628200000 (-652579814100000)), .delete 1 1,
  .insert 1 2 (vertex 48686600000 28612100000 4857969254879837400000), .delete 1 1,
  .insert 1 1 (vertex 67803500000 26319300000 65062742688755900000), .delete 1 1,
  .insert 1 2 (vertex 160900000 54146000000 363596094400000), .delete 1 1,
  .insert 1 0 (vertex 27377400000 72551500000 615235400000), .delete 1 1,
  .insert 1 0 (vertex 27375700000 72550100000 (-804229300000)), .delete 1 1,
  .insert 1 0 (vertex 27223100000 72702700000 (-482537600000)), .delete 1 1,
  .insert 1 1 (vertex 27070500000 72855300000 804229300000), .delete 1 1,
  .insert 1 0 (vertex 27072000000 72857000000 615235400000), .delete 1 1,
  .insert 1 2 (vertex 64875000000 26789400000 1016286208220425300000), .delete 1 1,
  .insert 1 0 (vertex 55533400000 27236500000 3390884103706060900000), .delete 1 1,
  .insert 1 0 (vertex 56754900000 43222000000 (-22616350386822200000)), .delete 1 1,
  .insert 1 0 (vertex 46532827500000 332474099500000 2502999191837673300000), .delete 1 1,
  .insert 1 0 (vertex 47441800000 26629400000 5000000000000000000000), .delete 1 1,
  .insert 1 1 (vertex 83435900000 110645400000 (-626345853800000)), .delete 1 1,
  .insert 1 0 (vertex 83113700000 110386000000 (-624801733500000)), .delete 1 1,
  .insert 1 0 (vertex 27179400000 72913500000 (-627298900000)), .delete 1 1,
  .insert 1 0 (vertex 27172600000 72906400000 (-1524014600000)), .delete 1 1,
  .insert 1 0 (vertex 27160600000 72894200000 (-2223694100000)), .delete 1 1,
  .insert 1 0 (vertex 27145000000 72878300000 (-2629829900000)), .delete 1 1,
  .insert 1 0 (vertex 27128000000 72861000000 (-2694168200000)), .delete 1 1,
  .insert 1 0 (vertex 27111600000 72844300000 (-2408666800000)), .delete 1 1,
  .insert 1 0 (vertex 27098100000 72830600000 (-1805494800000)), .delete 1 1,
  .insert 1 0 (vertex 27089300000 72821500000 (-965075200000)), .delete 1 1,
  .insert 1 0 (vertex 27086300000 72818200000 804229300000), .delete 1 1,
  .insert 1 2 (vertex 27212500000 72692100000 (-482537600000))]

/-- The moves of part 7 are checked. -/
theorem third_run7 :
    run thirdSteps7 third6 =
      some third7 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
