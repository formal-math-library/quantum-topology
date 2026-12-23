/-
Checked moves of the stretch between the first and the second slide, file 8.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.SecondEnds
import Canon.Lemmas.Knot.CompanionChain.SecondStates1

/-!
# Checked moves of the stretch between the first and the second slide, file 8

## Main results

* `Knot.CompanionChain.second_run8`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 8 of the stretch between the first and the second slide. -/
def secondSteps8 : List Step := [
  .delete 3 0, .delete 3 39, .insert 3 0 (vertex 9376800952 9368399694 (-90000000038)),
  .delete 3 1, .delete 3 0, .delete 3 37,
  .insert 3 2 (vertex 2597724688 5731550950 (-131310763237500)),
  .insert 3 37 (vertex 50598566573 49435899690 258749999924),
  .insert 3 1 (vertex 19682241298 19385274014 (-2812499874)),
  .insert 3 0 (vertex 29987682705 29402149014 84375000126),
  .insert 3 2 (vertex 9376799885 9368399007 (-89999999937)), .delete 3 1, .delete 3 0,
  .delete 3 39, .insert 3 0 (vertex 9376799003 9368399920 (-89999999937)), .delete 3 1,
  .delete 3 0, .delete 3 37, .insert 3 2 (vertex (-17739499284) (-5179000698) (-524973052950000)),
  .insert 3 37 (vertex 46609361511 45558399927 225000000125),
  .insert 3 1 (vertex 27993080421 27463400558 67500000034),
  .insert 3 1 (vertex 9376799693 9368400952 (-90000000036)), .delete 3 1, .delete 3 0,
  .delete 3 38, .insert 3 0 (vertex 41290424689 40388400948 179999999928),
  .insert 3 1 (vertex 25333612839 24878400929 44999999853),
  .insert 3 1 (vertex 9376800853 9368400521 (-90000000080)), .delete 3 1, .delete 3 0,
  .delete 3 38, .insert 3 0 (vertex 9376800707 9368399292 (-90000000001)), .delete 3 1,
  .insert 3 34 (vertex 51928300994 50728400124 270000009749), .delete 3 39,
  .insert 3 38 (vertex 6275799919 12192100035 (-255888124942950)), .delete 3 39, .delete 2 32,
  .delete 3 1, .insert 3 1 (vertex 51928300994 50728400124 270000009747), .delete 3 38,
  .insert 3 0 (vertex 6275799919 12192100035 (-255888124943694)), .delete 3 38,
  .insert 3 36 (vertex 57538899363 (-62701600771) 37088351399975), .delete 3 38,
  .insert 3 37 (vertex 93244900169 (-42148899181) (-627179418273676)), .delete 3 38, .delete 3 1,
  .delete 2 28, .insert 3 0 (vertex 93244900169 (-42148899181) (-627179418274892)), .delete 3 37,
  .insert 1 1 (vertex 38169800000 (-38282600000) (-17599400000)),
  .insert 1 1 (vertex 38224200000 (-38121100000) (-12446900000)),
  .insert 1 1 (vertex 38226300000 (-38123000000) (-12455600000)),
  .insert 3 24 (vertex 38200000895 (-38200000005) (-14999999173)), .delete 3 37,
  .insert 3 0 (vertex 35559400896 (-46233900443) (-270000000000)), .delete 3 37,
  .insert 2 18 (vertex (-1539900000) (-121249300000) (-58154900000)),
  .insert 3 1 (vertex (-1539899835) (-121249298773) (-58154900469)), .delete 1 4, .delete 1 1,
  .insert 1 0 (vertex 38197200000 (-38205100000) (-15102900000)),
  .insert 1 1 (vertex (-12711200000) (-98930300000) (-47566600000)),
  .insert 3 3 (vertex (-53999999307) (-216) 704), .delete 3 38,
  .insert 3 37 (vertex (-1539899832) (-121249298801) (-58154900393)), .delete 3 38, .delete 2 1,
  .delete 3 1, .insert 3 0 (vertex (-27769949361) (-60624650090) (-29077449236)),
  .insert 3 1 (vertex (-54000000761) (-210) 730), .delete 3 1, .delete 1 5,
  .insert 3 30 (vertex (-129899698080) 4351301707 (-695555828203916)), .delete 3 38,
  .insert 3 0 (vertex (-61419099690) 112115799049 (-282027263700000)),
  .insert 2 25 (vertex (-61419100000) 112115800000 (-282027263700000)),
  .insert 3 2 (vertex (-129899698080) 4351301707 (-695555828203927)), .delete 3 39,
  .insert 3 2 (vertex 11643799763 53116199028 (-270000000051)), .delete 3 39,
  .insert 3 38 (vertex (-61419099846) 112115798834 (-282027262902249)), .delete 3 39, .delete 3 1,
  .delete 2 1, .insert 3 21 (vertex 84318399835 (-47287074014) (-461112478575000)),
  .insert 3 18 (vertex (-61419099667) 112115799057 (-282027263700000)), .delete 3 39,
  .insert 3 26 (vertex 11771500001 (-47347301000) (-270000000000)), .delete 3 39,
  .insert 3 38 (vertex 57538899715 (-62701600959) 37088351399977), .delete 3 39, .delete 3 1,
  .delete 2 20, .insert 3 17 (vertex 3842499456 17528300812 90000000353), .delete 3 38,
  .insert 3 1 (vertex 9154779598986 1198482999946 3583727200683),
  .insert 2 13 (vertex 9154779600000 1198483000000 3583727200000),
  .insert 3 3 (vertex 27007009927 5784301239 (-661179903455384)), .delete 3 39,
  .insert 3 38 (vertex 9154769479055 1198481712386 3583712643979), .delete 3 39, .delete 3 1,
  .delete 2 1, .insert 3 1 (vertex 27007000993 5784300124 (-661179904755538)), .delete 3 38,
  .insert 3 0 (vertex 9154779598988 1198482999871 3583727198544), .delete 3 38,
  .insert 3 1 (vertex 27007000313 5784299048 (-661179904873791)), .delete 3 1,
  .insert 3 37 (vertex 9154779599021 1198483000277 3583727198666), .delete 3 38,
  .insert 3 4 (vertex (-1539899781) (-121249299024) (-58154900527)), .delete 3 38,
  .insert 3 37 (vertex 27007000320 5784299048 (-661179904873763)), .delete 3 38, .delete 2 1,
  .delete 3 1, .insert 3 0 (vertex 27007000320 5784299048 (-661179904873766)), .delete 3 37,
  .insert 3 36 (vertex 3842499427 17528300819 90000000320), .delete 3 37,
  .insert 3 36 (vertex (-61419099784) 112115799024 (-282027263700000)), .delete 3 37, .delete 3 1,
  .delete 2 26, .insert 3 14 (vertex 86504099830 58621200989 803596078256302), .delete 3 36,
  .insert 3 35 (vertex 13343699808 21707800976 (-1467836496131078)), .delete 3 36, .delete 3 1,
  .delete 2 11, .insert 3 1 (vertex 86504099830 58621200989 803596078256237), .delete 3 35,
  .insert 3 0 (vertex 13343699808 21707800976 (-1467836496131107)), .delete 3 35,
  .insert 3 33 (vertex (-2540990700989) 15963590499852 (-358753010900000)), .delete 3 35,
  .insert 3 34 (vertex (-38200000929) 38200000370 5000000011), .delete 3 35, .delete 3 1,
  .delete 2 23, .insert 3 30 (vertex 27007000736 5784299320 (-661179904879344)), .delete 3 34,
  .insert 3 0 (vertex 9154779599764 1198483000224 3583727198888), .delete 3 34,
  .insert 3 1 (vertex 44281311899221 (-39128952399313) (-52949647900353)),
  .insert 2 23 (vertex 44281311900000 (-39128952400000) (-52949647900000)),
  .insert 3 3 (vertex (-1539899750) (-121249299276) (-58154900686)), .delete 3 35,
  .insert 3 34 (vertex 44281311891921 (-39128952391938) (-52949647888845)), .delete 3 35,
  .delete 3 1, .delete 2 1, .insert 3 4 (vertex (-38200000924) 38200000382 5000000000),
  .delete 3 34, .delete 2 3, .delete 3 1, .delete 3 0, .delete 2 0,
  .insert 3 29 (vertex (-1539899690) (-121249299398) (-58154900742)), .delete 3 32,
  .insert 3 31 (vertex 9154779598839 1198483000535 3583727198805), .delete 3 32, .delete 3 1,
  .delete 2 21, .insert 3 0 (vertex 4576619850283 538616850420 1762786149137),
  .insert 3 2 (vertex (-1539899010) (-121249299857) (-58154900681)), .delete 3 32, .delete 3 1,
  .delete 3 29, .insert 3 22 (vertex (-44855789325) (-19726399158) (-1049855844461759)),
  .delete 3 30, .insert 3 0 (vertex (-11134099223) (-14535900630) (-163829993200000)),
  .insert 2 15 (vertex (-11134100000) (-14535900000) (-163829993200000)),
  .insert 3 2 (vertex (-44855789325) (-19726399158) (-1049855844459901)), .delete 3 31,
  .insert 3 2 (vertex 800700954 (-19228400301) (-90000000001)), .delete 3 31,
  .insert 3 30 (vertex (-11134098849) (-14535899378) (-163829982257783)), .delete 3 31,
  .delete 3 1, .delete 2 1, .insert 3 0 (vertex (-11134098849) (-14535899378) (-163829982258144)),
  .delete 3 30, .insert 3 11 (vertex (-54000000930) 368 1084), .delete 3 30, .delete 2 10,
  .delete 3 1, .insert 3 2 (vertex 13343699634 21707800929 (-1467836496127341)), .delete 3 29,
  .delete 3 28, .delete 2 0, .insert 3 1 (vertex 13343699634 21707800929 (-1467836496127567)),
  .delete 3 28, .insert 1 1 (vertex (-11671700000) (-97692000000) (-46904200000)),
  .insert 1 1 (vertex (-470700000) (-123650500000) (-59369500000)),
  .insert 1 1 (vertex (-756300000) (-123184700000) (-59149400000)),
  .insert 3 1 (vertex 13343699059 21707800364 (-1467836495962533)), .delete 3 28, .delete 2 21,
  .delete 3 27, .insert 3 0 (vertex 9622800298 (-14031474045) (-1100891910425000)),
  .insert 3 2 (vertex 31633799922 30936149003 (-899978352225000)),
  .insert 3 0 (vertex 14486831345 22284570880 (-1432345361639062)),
  .insert 3 1 (vertex 15629963492 22861343621 (-1396854227678125)),
  .insert 3 1 (vertex 17916225393 24014888419 (-1325871959756250)),
  .insert 3 28 (vertex 5901900910 (-49770749585) (-733947325250000)),
  .insert 3 3 (vertex 13343699383 21707799854 (-1467836485280398))]

/-- The moves of part 8 are checked. -/
theorem second_run8 :
    run secondSteps8 second7 =
      some second8 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
